import OMAReductions.R_oeis_a062964_R1_H2_R1

/-! A uniform upper bound for the tail of the Bailey–Crandall recurrence. -/

namespace HexCorrection

/-- Numerator of the correction added at the m-th step of the recurrence. -/
def numerator (m : Int) := 120 * m^2 - 89 * m + 16

/-- Denominator of the correction added at the m-th step of the recurrence. -/
def denominator (m : Int) := 512 * m^4 - 1024 * m^3 + 712 * m^2 - 206 * m + 21

/-- For m ≥ 2 the correction is positive and strictly smaller than
15 / (64 (m - 1)²). The last inequality clears the positive denominators. -/
theorem tail_term_bound (m : Nat) (hm : 2 ≤ m) :
    0 < numerator m ∧ 0 < denominator m ∧
      64 * ((m : Int) - 1)^2 * numerator m < 15 * denominator m := by
  obtain ⟨k, rfl⟩ : ∃ k : Nat, m = k + 2 := ⟨m - 2, by omega⟩
  have hn : 0 ≤ (k : Int) := by omega
  have h2 : 0 ≤ (k : Int)^2 := by grind
  have h3 : 0 ≤ (k : Int)^3 := by grind
  have h4 : 0 ≤ (k : Int)^4 := by grind
  simp only [numerator, denominator, Int.natCast_add]
  grind

end HexCorrection

namespace HexTail
open OMA.S_oeis_a062964

def correction (q : Rat) : Rat :=
  (120*q^2 - 89*q + 16) / (512*q^4 - 1024*q^3 + 712*q^2 - 206*q + 21)

/-- The correction at step j+1 is strictly below 15/(64 n²) whenever j≥n≥1. -/
theorem step_bound (n j : Nat) (hn : 1 ≤ n) (hj : n ≤ j) :
    16 * correction ((j : Rat) + 1) < 15 * (1 / (4*(n : Rat)^2)) := by
  let u := 120*((j : Rat)+1)^2 - 89*((j : Rat)+1)+16
  let v := 512*((j : Rat)+1)^4-1024*((j : Rat)+1)^3+712*((j : Rat)+1)^2-206*((j : Rat)+1)+21
  have ⟨hu₀,hv₀,poly₀⟩ := HexCorrection.tail_term_bound (j + 1) (by omega)
  simp only [HexCorrection.numerator, HexCorrection.denominator, Int.natCast_add, Int.cast_ofNat_Int] at hu₀ hv₀ poly₀
  have hu : 0 < u := by
    simpa [u, Rat.intCast_natCast] using Rat.intCast_pos.mpr hu₀
  have hv : 0 < v := by
    simpa [v, Rat.intCast_natCast] using Rat.intCast_pos.mpr hv₀
  have poly : 64*(j : Rat)^2*u < 15*v := by
    simpa [u,v, Rat.intCast_natCast] using Rat.intCast_lt_intCast.mpr poly₀
  have hs := Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_left hj (2 : Nat))
  simp only [Rat.natCast_pow] at hs
  have mu := Rat.mul_le_mul_of_nonneg_right hs (Rat.le_of_lt hu)
  have p := Rat.mul_pos (by decide : (0:Rat)<4) (Rat.pow_pos (n:=2) (Rat.natCast_pos.mpr (show 0<n by omega)))
  have a := Rat.div_mul_cancel (a:=u) (Rat.ne_of_gt hv)
  have h := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt p)
  change 16*(u/v) < 15*(1 / (4*(n : Rat)^2))
  apply (Rat.mul_lt_mul_right p).mp
  apply (Rat.mul_lt_mul_right hv).mp
  have e₁ : 16*(u/v)*(4*(n : Rat)^2)*v = 64*(n : Rat)^2*u := by grind
  have e₂ : 15*(1/(4*(n : Rat)^2))*(4*(n : Rat)^2)*v = 15*v := by grind
  rw [e₁,e₂]
  have mid : 64*(n : Rat)^2*u ≤ 64*(j : Rat)^2*u := by
    have e₃ : 64*(n : Rat)^2*u = 64*((n : Rat)^2*u) := by grind
    have e₄ : 64*(j : Rat)^2*u = 64*((j : Rat)^2*u) := by grind
    rw [e₃,e₄]
    exact Rat.mul_le_mul_of_nonneg_left mu (by decide)
  grind only

/-- A positive first-step spare grows without bound under subsequent steps. -/
theorem tail (n : Nat) (hn : 1 ≤ n) :
    ∃ k : Nat, n ≤ k ∧
      16*(x k+1/15)/16^k < (16*x n+1/(4*(n : Rat)^2))/16^n := by
  let B : Rat := 1/(4*(n : Rat)^2)
  let W (s : Nat) : Rat := 16^s*(16*x n+B)-16*x (n+s)
  have w₀ : W 0 = B := by simp only [W, Rat.pow_zero, Nat.add_zero]; grind
  have step (s : Nat) : W (s+1) = 16*W s - 16*correction (((n+s : Nat):Rat)+1) := by
    dsimp only [W]
    have xs : x (n+(s+1)) = 16*x (n+s)+correction (((n+s : Nat):Rat)+1) := rfl
    rw [xs, Rat.pow_succ]
    grind
  have grow (s : Nat) : 16*W s-15*B < W (s+1) := by
    rw [step]
    have := step_bound n (n+s) hn (by omega)
    dsimp only [B]
    grind only
  let d := W 1 - B
  have hd : 0 < d := by
    have h := grow 0
    rw [w₀] at h
    dsimp only [d]
    grind only
  have lower (s : Nat) : B+((s:Rat)+1)*d ≤ W (s+1) := by
    induction s with
    | zero =>
      dsimp only [d]
      change B+(0+1)*(W 1-B) ≤ W 1
      grind only
    | succ s ih =>
      have g := grow (s+1)
      have hprod := Rat.mul_nonneg (Rat.natCast_nonneg (a:=s)) (Rat.le_of_lt hd)
      rw [show ((s+1:Nat):Rat) = (s:Rat)+1 by simp]
      grind only
  let H := ((16/15 : Rat)-B)/d
  let s := (H.floor + 1).toNat
  have hh : H < (s : Rat)+1 := by
    have lt := Rat.lt_floor_add_one H
    have le : H.floor+1 ≤ (s : Int) := by dsimp [s]; omega
    have hcast := Rat.intCast_le_intCast.mpr le
    rw [Rat.intCast_natCast] at hcast
    grind only
  have big := (Rat.div_lt_iff hd).mp hh
  have hl := lower s
  have ww : 16/15 < W (s+1) := by grind only
  refine ⟨n+(s+1), by omega, ?_⟩
  have powa (a b : Nat) : (16:Rat)^(a+b) = 16^a*16^b := by
    induction b with
    | zero => simp
    | succ b ih => rw [Nat.add_succ, Rat.pow_succ, ih, Rat.pow_succ]; grind
  have pn := Rat.pow_pos (n:=n) (by decide : 0 < (16:Rat))
  have ps := Rat.pow_pos (n:=s+1) (by decide : 0 < (16:Rat))
  have pns := Rat.mul_pos pn ps
  change 16*(x (n+(s+1))+1/15)/16^(n+(s+1)) < (16*x n+B)/16^n
  rw [powa]
  apply (Rat.div_lt_iff pns).mpr
  have cancel := Rat.div_mul_cancel (a:=16*x n+B) (Rat.ne_of_gt pn)
  have eqn : (16*x n+B)/16^n*(16^n*16^(s+1)) = 16^(s+1)*(16*x n+B) := by grind
  rw [eqn]
  dsimp only [W] at ww
  grind only

end HexTail

theorem OMA.solution : OMA.R_oeis_a062964_R1_H2_R1.H1 := HexTail.tail
