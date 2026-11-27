-- Copyright (c) 2026 Martin Rinard
import Std.Tactic.BVDecide  -- kept for its simp set; `bv_decide` itself is not used

/-!
# BitVec reassembly lemmas for loadImm64

These lemmas prove that decomposing a 64-bit value into 16-bit chunks
and reassembling via mask/shift/or recovers the original value.
They are proved bit by bit in the kernel (no `bv_decide`), so they add no
compiler-trust axioms (`Lean.ofReduceBool`/`Lean.trustCompiler`).
-/

private theorem ffff_getLsbD (i : Nat) : (0xFFFF#64).getLsbD i = decide (i < 16) := by
  rw [show (0xFFFF#64) = BitVec.ofNat 64 (2^16 - 1) from rfl, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one]
  by_cases h : i < 16
  · simp [h]; omega
  · simp [h]

/-- A zero 16-bit chunk at offset `s` means those bits of `bits` are zero. -/
private theorem chunk_zero (bits : BitVec 64) (s : Nat) (h : (bits >>> s) &&& 0xFFFF#64 = 0) :
    ∀ k (hk : k < 64), s ≤ k → k < s + 16 → bits[k] = false := by
  intro k hk h1 h2
  rw [← BitVec.getLsbD_eq_getElem]
  have := congrArg (fun x => BitVec.getLsbD x (k - s)) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, ffff_getLsbD] at this
  rw [show s + (k - s) = k by omega, show decide (k - s < 16) = true by simp; omega,
    Bool.and_true] at this
  simpa using this

/-- Bitwise proof of a chunk-reassembly identity: compare bit by bit. Zero-chunk
    hypotheses must first be turned into per-bit facts with `chunk_zero`. -/
macro "bv_chunks" : tactic => `(tactic| (
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, ffff_getLsbD]
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> simp [*] <;> omega))

/-- The full 16-bit chunk reassembly identity on BitVec 64:
    decomposing into 4 chunks and reassembling via insertBits gives back the original. -/
theorem bv_reassemble (bits : BitVec 64) :
    let w0 : BitVec 64 := bits &&& 0xFFFF#64
    let w1 : BitVec 64 := (bits >>> 16) &&& 0xFFFF#64
    let w2 : BitVec 64 := (bits >>> 32) &&& 0xFFFF#64
    let w3 : BitVec 64 := (bits >>> 48) &&& 0xFFFF#64
    ((((w0 &&& ~~~(0xFFFF#64 <<< 16)) ||| (w1 <<< 16)) &&&
      ~~~(0xFFFF#64 <<< 32)) ||| (w2 <<< 32)) &&&
      ~~~(0xFFFF#64 <<< 48) ||| (w3 <<< 48) = bits := by
  intro w0 w1 w2 w3; simp only [w0, w1, w2, w3]; bv_chunks

-- Partial reassembly variants (when some chunks are zero, the insertBits is skipped)
theorem bv_reassemble_110 (bits : BitVec 64) (hw3 : (bits >>> 48) &&& 0xFFFF#64 = 0) :
    (((bits &&& 0xFFFF#64) &&& ~~~(0xFFFF#64 <<< 16) ||| ((bits >>> 16) &&& 0xFFFF#64) <<< 16) &&&
      ~~~(0xFFFF#64 <<< 32)) ||| ((bits >>> 32) &&& 0xFFFF#64) <<< 32 = bits := by
  have z3 := chunk_zero bits 48 hw3; clear hw3; bv_chunks
theorem bv_reassemble_101 (bits : BitVec 64) (hw2 : (bits >>> 32) &&& 0xFFFF#64 = 0) :
    ((bits &&& 0xFFFF#64) &&& ~~~(0xFFFF#64 <<< 16) ||| ((bits >>> 16) &&& 0xFFFF#64) <<< 16) &&&
      ~~~(0xFFFF#64 <<< 48) ||| ((bits >>> 48) &&& 0xFFFF#64) <<< 48 = bits := by
  have z2 := chunk_zero bits 32 hw2; clear hw2; bv_chunks
theorem bv_reassemble_100 (bits : BitVec 64) (hw2 : (bits >>> 32) &&& 0xFFFF#64 = 0)
    (hw3 : (bits >>> 48) &&& 0xFFFF#64 = 0) :
    (bits &&& 0xFFFF#64) &&& ~~~(0xFFFF#64 <<< 16) ||| ((bits >>> 16) &&& 0xFFFF#64) <<< 16 = bits := by
  have z2 := chunk_zero bits 32 hw2; clear hw2; have z3 := chunk_zero bits 48 hw3; clear hw3; bv_chunks
theorem bv_reassemble_011 (bits : BitVec 64) (hw1 : (bits >>> 16) &&& 0xFFFF#64 = 0) :
    ((bits &&& 0xFFFF#64) &&& ~~~(0xFFFF#64 <<< 32) ||| ((bits >>> 32) &&& 0xFFFF#64) <<< 32) &&&
      ~~~(0xFFFF#64 <<< 48) ||| ((bits >>> 48) &&& 0xFFFF#64) <<< 48 = bits := by
  have z1 := chunk_zero bits 16 hw1; clear hw1; bv_chunks
theorem bv_reassemble_010 (bits : BitVec 64) (hw1 : (bits >>> 16) &&& 0xFFFF#64 = 0)
    (hw3 : (bits >>> 48) &&& 0xFFFF#64 = 0) :
    (bits &&& 0xFFFF#64) &&& ~~~(0xFFFF#64 <<< 32) ||| ((bits >>> 32) &&& 0xFFFF#64) <<< 32 = bits := by
  have z1 := chunk_zero bits 16 hw1; clear hw1; have z3 := chunk_zero bits 48 hw3; clear hw3; bv_chunks
theorem bv_reassemble_001 (bits : BitVec 64) (hw1 : (bits >>> 16) &&& 0xFFFF#64 = 0)
    (hw2 : (bits >>> 32) &&& 0xFFFF#64 = 0) :
    (bits &&& 0xFFFF#64) &&& ~~~(0xFFFF#64 <<< 48) ||| ((bits >>> 48) &&& 0xFFFF#64) <<< 48 = bits := by
  have z1 := chunk_zero bits 16 hw1; clear hw1; have z2 := chunk_zero bits 32 hw2; clear hw2; bv_chunks
theorem bv_reassemble_000 (bits : BitVec 64) (hw1 : (bits >>> 16) &&& 0xFFFF#64 = 0)
    (hw2 : (bits >>> 32) &&& 0xFFFF#64 = 0) (hw3 : (bits >>> 48) &&& 0xFFFF#64 = 0) :
    bits &&& 0xFFFF#64 = bits := by
  have z1 := chunk_zero bits 16 hw1; clear hw1; have z2 := chunk_zero bits 32 hw2; clear hw2; have z3 := chunk_zero bits 48 hw3; clear hw3; bv_chunks

-- ============================================================
-- BitVec srem identity: a - sdiv(a,b) * b = srem(a,b)
-- Used in the ARM correctness proof for the BinOp.mod case.
-- ============================================================

private theorem nat_div_mul_add_mod (n m : Nat) : n / m * m + n % m = n := by
  have := Nat.div_add_mod n m; rw [Nat.mul_comm] at this; exact this

theorem BitVec.udiv_mul_add_umod {w : Nat} (a b : BitVec w) :
    a / b * b + a % b = a := by
  apply BitVec.eq_of_toNat_eq
  have hlt := a.isLt; have hmul_le := Nat.div_mul_le_self a.toNat b.toNat
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_udiv,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hmul_le hlt),
      BitVec.toNat_umod, nat_div_mul_add_mod, Nat.mod_eq_of_lt hlt]

theorem BitVec.sub_udiv_mul_eq_umod {w : Nat} (a b : BitVec w) :
    a - a / b * b = a % b := by
  apply BitVec.eq_of_toNat_eq
  have hlt := a.isLt; have hmul_le := Nat.div_mul_le_self a.toNat b.toNat
  have hmul_lt := Nat.lt_of_le_of_lt hmul_le hlt
  rw [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv,
      Nat.mod_eq_of_lt hmul_lt, BitVec.toNat_umod,
      show 2 ^ w - a.toNat / b.toNat * b.toNat + a.toNat = 2 ^ w + a.toNat % b.toNat from
        by have := nat_div_mul_add_mod a.toNat b.toNat; omega,
      Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hlt)]

/-- The signed remainder identity: `a - sdiv(a,b) * b = srem(a,b)`.
    Proved by case-splitting on the sign bits and reducing to the unsigned identity. -/
theorem BitVec.srem_eq_sub_sdiv_mul {w : Nat} (a b : BitVec w) :
    a - BitVec.sdiv a b * b = BitVec.srem a b := by
  unfold BitVec.srem BitVec.sdiv
  rcases ha : a.msb <;> rcases hb : b.msb <;> simp
  case false.false => exact BitVec.sub_udiv_mul_eq_umod a b
  case false.true =>
    have h := BitVec.sub_udiv_mul_eq_umod a (-b)
    rw [BitVec.mul_neg, BitVec.sub_eq_add_neg, BitVec.neg_neg] at h; exact h
  case true.false =>
    have h := BitVec.sub_udiv_mul_eq_umod (-a) b
    rw [← h, BitVec.neg_sub, BitVec.neg_neg, BitVec.add_comm]
  case true.true =>
    have h := BitVec.sub_udiv_mul_eq_umod (-a) (-b)
    rw [BitVec.mul_neg, BitVec.sub_eq_add_neg, BitVec.neg_neg] at h
    rw [← h, BitVec.neg_add, BitVec.neg_neg]
