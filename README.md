<!-- Copyright (c) 2026 Martin Rinard -->
# Axon

A verified optimizing compiler for a small imperative language, built in **Lean 4**.
Axon compiles `WhileLang` → three-address code (`TAC`) → **ARM64** assembly, and its
optimizer is verified by **translation validation** in the *credible compilation* style:
each optimization pass emits a machine-checkable **certificate**, and a **proven** checker
(`checkCertificateExec`) validates that certificate against a soundness theorem. A pass may
be written and tuned freely; if its certificate does not check, the transformed program is
rejected — so the trusted core never depends on any pass being correct.

## What is verified

The top-level correctness theorems are the **backward refinement theorems** in
[PipelineCorrectness.lean](CredibleCompilation/PipelineCorrectness.lean). Each assumes only
that the driver succeeded (`compileProgramAst prog noOpt = .ok r`) and a fact about the ARM
program, and concludes a fact about the source program:

| Theorem | If the ARM program … | then the source program … |
| --- | --- | --- |
| [`compileProgramAst_arm_halts_implies_program_halts`](CredibleCompilation/PipelineCorrectness.lean#L1949) | reaches `haltFinal` | halts, with observables matching the ARM state |
| [`compileProgramAst_arm_div_implies_program_unsafe_div`](CredibleCompilation/PipelineCorrectness.lean#L1975) | reaches the div-by-zero handler | divides by zero |
| [`compileProgramAst_arm_bounds_implies_program_unsafe_bounds`](CredibleCompilation/PipelineCorrectness.lean#L1999) | reaches the bounds-error handler | indexes an array out of bounds |
| [`compileProgramAst_arm_diverges_implies_program_diverges`](CredibleCompilation/PipelineCorrectness.lean#L2023) | diverges | diverges (`run fuel = .outOfFuel` at every fuel) |

Two further theorems complete the picture:
[`compileProgramAst_arm_behavior_exhaustive`](CredibleCompilation/PipelineCorrectness.lean#L4136)
says every compiled program does exactly one of the four things above, and
[`compileProgramAst_total`](CredibleCompilation/PipelineCorrectness.lean#L921) says the driver
succeeds on every well-formed program. Together: every behavior of the compiled program is a
behavior of the source program.

The forward theorems (`compileProgramAst_correctness`, `while_to_arm_correctness` and the
`*_preservation` families) are supporting results. Their premise is about the optimized TAC
program, not the source program.

### Intended semantics

These are deliberate choices of the language definition. Compiler and proofs both follow
them.

- **Float ordered comparisons are true on NaN.** `<`, `<=`, `>`, `>=` follow the AArch64
  `lt`/`le` conditions after `fcmp`, which hold when the comparison is unordered. So if either
  operand is NaN, all four are true. IEEE 754 (and C) make them false. `==` and `!=` follow IEEE.
- **`fmadd`/`fmsub` mean multiply, then add/subtract.** `FloatTernOp.eval` rounds twice
  ([Core.lean](CredibleCompilation/Core.lean)). The emitted ARM `fmadd`/`fmsub` rounds once, so
  with FMA fusion (default pipeline) a result can differ in the last bit from `-O0`.
- **Float addition is commutative, including on NaN.** The semantics treats `a + b` and `b + a`
  as equal (axiom `FloatBinOp.fadd_comm`), so the sign and payload of a NaN sum are unspecified.
  AArch64 returns the first NaN operand, so the optimizer may print `nan` where `-O0` prints `-nan`.
- **`>` and `>=` evaluate their right operand first.** The parser rewrites `a > b` to `b < a` and
  `a >= b` to `b <= a`. This is visible only when both operands fail: `(1 / z) > A[5]` reports the
  bounds error, not the division by zero.

The verified surface includes:

- **Front end** — type system and semantics for `WhileLang`
  ([TypeSystem.lean](CredibleCompilation/TypeSystem.lean), [Semantics.lean](CredibleCompilation/Semantics.lean)).
  The parser ([Parser.lean](CredibleCompilation/Parser.lean)) is **not** verified: the theorems
  start from the parsed program.
- **Certificate checker** — the proven `checkCertificateExec` and the certificate algebra
  ([ExecChecker.lean](CredibleCompilation/ExecChecker.lean), [Core.lean](CredibleCompilation/Core.lean), [PropChecker.lean](CredibleCompilation/PropChecker.lean)).
- **Optimization passes** — constant/copy propagation, CSE, DCE, DAE, LICM, rematerialization,
  constant hoisting, peephole, FMA fusion, register allocation, and a validated interval (bounds)
  analysis. Each emits a certificate; passes not wired into the
  default pipeline are retained as verified library code.
- **Back end** — code generation to ARM64 with a verified, encodability-checked instruction
  encoder ([AsmEnc.lean](CredibleCompilation/AsmEnc.lean)): immediate/offset forms carry their real
  AArch64 encodability constraints as theorems (`emitCmd_wf`), a legalizing emitter rewrites any
  out-of-range operand, and `decode_emitCmd` proves the encoding is a faithful round-trip.
- **ARM64 semantics & correctness** — a machine model and the simulation/behavior-exhaustion
  proofs relating TAC execution to ARM execution
  ([ArmSemantics.lean](CredibleCompilation/ArmSemantics.lean), [ArmCorrectness.lean](CredibleCompilation/ArmCorrectness.lean), [PipelineCorrectness.lean](CredibleCompilation/PipelineCorrectness.lean)).

### Limitations

- **Printed output is outside the verified guarantee.** The semantics do not model output:
  `printInt`, `printBool`, `printFloat` and `printString` only evaluate their argument (source
  and TAC) or clobber caller-saved registers (ARM). The theorems cover the final state and the
  outcome (halt, error, divergence), not what the program prints. The certificate checker does
  not check prints either, so a pass that changed or removed a print would still be accepted.
  The passes in the default pipeline keep every print, but no proof enforces this.
- **Compile-time and assembler limits.** These fail loudly rather than miscompile. The
  default pipeline is slow on large straight-line programs (600+ variables took over 10 minutes
  in an external audit). Very large frames (about 9,000 stack variables) overflow the assembler's
  literal pool.

### Trusted components

The theorems are about the ARM program `r.bodyFlat` run from `r.initArmState`. They rely on
the following, which are not proved:

- **Start state.** `initArmState` has all registers, stack and flags zero, with the PC at the
  first body instruction. The emitted prologue (frame setup, variable zeroing) and epilogue
  that connect this to the real process are not verified.
- **No inputs.** `Program.run` and `Program.interp` take an `inputs` list, but every theorem uses
  the default `[]`. The language has no input statement.
- **Labels.** `collectLabels` is not verified. `wellFormed` rejects `goto`, so it only places
  labels that no jump targets.
- **Toolchain.** The parser; the assembly text printer `ppInstr`, except the immediate and
  offset operands, which go through the verified encoder in `AsmEnc`; the system assembler and
  linker; and the C runtime ([`Compiler/runtime.c`](Compiler/runtime.c)) used for printing.

### Axiom cleanliness

[`AxiomCheck.lean`](CredibleCompilation/AxiomCheck.lean) provides `#assert_clean_axioms`, a
build-failing gate: it fails `lake build` unless the named theorem depends only on
`propext`, `Classical.choice`, and `Quot.sound` (in particular, it rejects any `sorry`). It is
asserted on the encoder theorems, which are axiom-clean.

The whole-pipeline theorems are **not** clean under that gate. They depend on exactly one further
axiom, the floating-point **trust axiom** `FloatBinOp.fadd_comm` (see
[Intended semantics](#intended-semantics)). `#assert_pipeline_axioms` enforces this at build time
for the top-level theorems. No proof uses `native_decide` or `bv_decide`, so Lean's compiler-trust
axioms (`Lean.ofReduceBool`/`Lean.trustCompiler`) are not involved. Float comparison is not an axiom: `FloatCmpOp.eval` is
defined as the AArch64 `fcmp` condition outcome (see [Intended semantics](#intended-semantics)).

## Building

Requires the Lean toolchain pinned in [`lean-toolchain`](lean-toolchain) (`leanprover/lean4:v4.28.0`),
installed via [`elan`](https://github.com/leanprover/elan), and Mathlib (pinned in
[`lakefile.toml`](lakefile.toml)).

```sh
lake exe cache get     # fetch prebuilt Mathlib artifacts (do this first)
lake build             # build and machine-check the verified library
lake build CCTests     # build the tests and worked examples (not in the default target)
```

## Executables

Built into `.lake/build/bin/` (e.g. `lake build compiler && ./.lake/build/bin/compiler foo.w -o foo`):

| Target | Root | Purpose |
| --- | --- | --- |
| `compiler` | [Compiler.lean](Compiler.lean) | Compile a `.w` program to an ARM64 executable |
| `checker` | [Main.lean](Main.lean) | Run the certificate checker over the bundled example certificates |
| `certaudit` | [Experiments/CertAudit.lean](Experiments/CertAudit.lean) | Audit the production fixpoint pipeline's certificates on a program |
| `certmutate` | [Experiments/CertMutate.lean](Experiments/CertMutate.lean) | Mutate certificates to probe checker soundness |
| `emi` | [Experiments/Emi.lean](Experiments/Emi.lean) | EMI-style equivalence-modulo-inputs testing |
| `t1`, `t1branch`, `t1stack`, `t1array` | [Harness/](Harness/) | Native co-simulation harnesses (TAC vs. ARM) |

## Layout

- [`CredibleCompilation/`](CredibleCompilation/) — the verified compiler library (front end, passes, checker, back end, proofs).
- [`Compiler.lean`](Compiler.lean), [`Main.lean`](Main.lean) — the compiler and checker entry points; [`Compiler/runtime.c`](Compiler/runtime.c) is the C runtime for typed-print calls.
- [`Experiments/`](Experiments/), [`Harness/`](Harness/) — testing tools and co-simulation harnesses.
- [`CCTests/`](CCTests/) — tests and worked examples.
- [`benchmarks/`](benchmarks/), [`tests/`](tests/), [`stress/`](stress/) — benchmark programs (Livermore loops), the differential test suite, and fuzzing/soundness campaigns.

## License

Dual-licensed: **GPLv3** for non-commercial use (including academic), or a commercial license.
See [LICENSE.md](LICENSE.md) for terms and contacts.
