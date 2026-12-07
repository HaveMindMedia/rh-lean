/-
Step A main theorems. 11-27-2026. Builds on senamakel/conjectures-lean bach-sharp-grh
(GPL-3.0): `BachSharp.sharp_large_of_GRH`, `BachSharp.sharp_small`, `BachSharp.SharpGap`.
-/
import BachSharp.Main
import BachSharpStepA.Sound
import BachSharpStepA.Compute

/-!
# Bach's sharp constant for every `m ≥ M0 = 16699000000000` (about `2^43.925`), under GRH

* `bach1657_stepA_of_GRH`: constant `1657/1000` on `M0 ≤ q < 5 · 2^49` (chunk `A0`, uniform
  budget with cut-off `P0 = 127`).
* `sharp_from_M0_of_GRH`: the sharp bound `(2/log² 3) log² q` for every `q ≥ M0` (with
  upstream's `sharp_large_of_GRH` above `5 · 2^49`).
* `sharp_outside_gapA_of_GRH`, `generators_outside_gapA_of_GRH`: every `q < 2^17` or `q ≥ M0`.
* `sharp_of_GRH_of_gapA`: GRH and the sharp bound on the smaller gap `2^17 ≤ q < M0` give
  `SharpSubgroupBound ∧ SharpGeneratorBound`; `gap_of_gapA`: the smaller gap gives upstream's
  `SharpGap`.
-/

namespace BachSharp.StepA

open Erdos985 (DirichletLNonvanishingRightOfHalf)

/-- The new lower end of the GRH range. -/
def M0 : ℕ := 16699000000000

/-- **Constant `1657/1000` for `M0 ≤ q < 5 · 2^49`, under GRH.** -/
theorem bach1657_stepA_of_GRH (hGRH : DirichletLNonvanishingRightOfHalf) (q : ℕ) [NeZero q]
    (hq : M0 ≤ q) (hq' : q < 5 * 2 ^ 49) (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ a : (ZMod q)ˣ, a ∉ H ∧ ((a : ZMod q).val : ℝ) ≤ 1657 / 1000 * Real.log q ^ 2 := by
  have hc : ((1657 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ) = 1657 / 1000 := by norm_num
  have := checkChunkP_sound chunk_ok_A0 q hq hq'
  rw [hc] at this
  exact bach_of_goodU hGRH q this H hH

/-- **The sharp bound for every modulus `q ≥ M0`, under GRH.** -/
theorem sharp_from_M0_of_GRH (hGRH : DirichletLNonvanishingRightOfHalf) (q : ℕ) [NeZero q]
    (hq : M0 ≤ q) (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ a : (ZMod q)ˣ, a ∉ H ∧ ((a : ZMod q).val : ℝ) ≤ sharpConst * Real.log q ^ 2 := by
  rcases Nat.lt_or_ge q (5 * 2 ^ 49) with h | h
  · obtain ⟨a, ha, hle⟩ := bach1657_stepA_of_GRH hGRH q hq h H hH
    exact ⟨a, ha, hle.trans (mul_le_mul_of_nonneg_right c1657_le_sharpConst (sq_nonneg _))⟩
  · exact sharp_large_of_GRH hGRH q h H hH

/-- **The sharp subgroup bound outside the smaller gap `2^17 ≤ q < M0`, under GRH.** -/
theorem sharp_outside_gapA_of_GRH (hGRH : DirichletLNonvanishingRightOfHalf) (q : ℕ) [NeZero q]
    (hq : q < 2 ^ 17 ∨ M0 ≤ q) (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ a : (ZMod q)ˣ, a ∉ H ∧ ((a : ZMod q).val : ℝ) ≤ sharpConst * Real.log q ^ 2 := by
  rcases hq with h | h
  · exact sharp_small q h H hH
  · exact sharp_from_M0_of_GRH hGRH q h H hH

/-- **The sharp generator bound outside the smaller gap, under GRH.** -/
theorem generators_outside_gapA_of_GRH (hGRH : DirichletLNonvanishingRightOfHalf) (m : ℕ)
    [NeZero m] (hm : m < 2 ^ 17 ∨ M0 ≤ m) :
    Subgroup.closure {u : (ZMod m)ˣ |
      ∃ a : ℕ, 0 < a ∧ (a : ℝ) ≤ sharpConst * Real.log m ^ 2 ∧ (u : ZMod m) = a} = ⊤ :=
  closure_eq_top_of_subgroup_bound m (sharp_outside_gapA_of_GRH hGRH m hm)

/-- The sharp bound on the moduli still not covered, `2^17 ≤ q < M0`. -/
def SharpGapA : Prop :=
  ∀ (q : ℕ) [NeZero q], 2 ^ 17 ≤ q → q < M0 → ∀ H : Subgroup (ZMod q)ˣ, H ≠ ⊤ →
    ∃ a : (ZMod q)ˣ, a ∉ H ∧ ((a : ZMod q).val : ℝ) ≤ sharpConst * Real.log q ^ 2

/-- Under GRH the smaller gap gives upstream's `SharpGap`. -/
theorem gap_of_gapA (hGRH : DirichletLNonvanishingRightOfHalf) (hgap : SharpGapA) :
    SharpGap := by
  intro q _ h1 h2 H hH
  rcases Nat.lt_or_ge q M0 with h | h
  · exact hgap q h1 h H hH
  · exact sharp_from_M0_of_GRH hGRH q h H hH

/-- **Reduction to the smaller gap.** -/
theorem sharp_of_GRH_of_gapA (hGRH : DirichletLNonvanishingRightOfHalf) (hgap : SharpGapA) :
    SharpSubgroupBound ∧ SharpGeneratorBound :=
  sharp_of_GRH_of_gap hGRH (gap_of_gapA hGRH hgap)

end BachSharp.StepA
