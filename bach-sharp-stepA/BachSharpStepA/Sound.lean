/-
Step A, soundness. Adapted from senamakel/conjectures-lean, conjectures/bach-sharp-grh
BachSharp/Sound.lean and lls-grh LLS/Bach2/Sound.lean (GPL-3.0), with the cut-off 53 of the
uniform budget replaced by a parameter P0. 11-27-2026.
-/
import BachSharp.Sound
import BachSharpStepACheck

/-!
# Soundness of the uniform block checker with free cut-off `P0`

`checkChunkP_sound`: `checkChunkP cn cd m w P0 lo hi = true` implies `GoodU (cn/cd) P0 q` for
every `lo ≤ q < hi`, and `bach_of_goodU` turns `GoodU` into the subgroup bound under GRH
(through lls-grh's `LLS.budgetU_nonpos`, which is stated for every cut-off `P0 ≥ 2`).
-/

namespace BachSharp.StepA

open Erdos985 (DirichletLNonvanishingRightOfHalf)
open Real Finset LLS LLS.Check BachSharp.Check

/-- What the uniform test certifies for a modulus `q`, constant `c` and cut-off `P0`. -/
def GoodU (c : ℝ) (P0 q : ℕ) : Prop :=
  2 ≤ P0 ∧ ∃ x : ℕ, (x : ℝ) ≤ c * Real.log q ^ 2 ∧ 64 ≤ x ∧ ∃ Pc : ℝ, Pc ≤ cesSum x ∧
    betP x P0 ≤ kap x ∧ 0 < base2 x Pc - kap x * Real.log q - costU x P0 (Real.log q)

/-- **From a certified modulus to the subgroup bound, under GRH.** -/
theorem bach_of_goodU (hGRH : DirichletLNonvanishingRightOfHalf) {c : ℝ} {P0 : ℕ} (q : ℕ)
    [NeZero q] (hq : GoodU c P0 q) (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ a : (ZMod q)ˣ, a ∉ H ∧ ((a : ZMod q).val : ℝ) ≤ c * Real.log q ^ 2 := by
  obtain ⟨hP0, x, hxq, hx64, Pc, hPc, hβκ, hU⟩ := hq
  by_contra hcon
  push Not at hcon
  obtain ⟨χ, hχ, hχH⟩ := Ankeny.exists_dirichletCharacter_trivial_on H hH
  have hval : ∀ n ≤ x, n.Coprime q → χ n = 1 := by
    intro n hn hcop
    set u := ZMod.unitOfCoprime n hcop
    have hu : u ∈ H := by
      by_contra hu
      have h1 := hcon u hu
      have e : (u : ZMod q).val = n % q := by simp [u, ZMod.val_natCast]
      have : ((n % q : ℕ) : ℝ) ≤ x := by exact_mod_cast (Nat.mod_le n q).trans hn
      rw [e] at h1
      linarith
    simpa [u] using hχH u hu
  have := budgetU_nonpos hGRH χ hχ x hx64 hval Pc hPc P0 hP0 hβκ
  linarith

lemma smallPN_eqP {P0 : ℕ} (hP0 : P0 ≤ NP) : smallPN P0 = (Finset.range NP).filter
    (fun p => p.Prime ∧ decide (p < P0) = true) := by
  ext p
  simp only [smallPN, Finset.mem_filter, Finset.mem_range]
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2, h1⟩
  · rintro ⟨-, h2, h1⟩; exact ⟨h1, h2⟩

/-- **Soundness of one block.** -/
theorem blockOKP_sound (cn cd m P0 a b : ℕ) (hcd : 0 < cd) (hm : 1 ≤ m) (ha : 3 ≤ a)
    (h : blockOKP cn cd m P0 a b = true) :
    ∀ q, a ≤ q → q < b → GoodU ((cn : ℝ) / cd) P0 q := by
  intro q hqa hqb
  have hd := mkBDC_ok cn cd m a b
  unfold blockOKP at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  generalize mkBDC cn cd m a b = d at h hd
  obtain ⟨⟨⟨hLa0, hxLa⟩, hside⟩, hU⟩ := h
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hLq0 : 0 ≤ Real.log q := Real.log_nonneg hq1
  have hLa : ((d.La : ℚ) : ℝ) ≤ Real.log q := by
    rw [hd.La]
    exact (logLo_le a m (by omega) hm).trans
      (Real.log_le_log (by exact_mod_cast (show 0 < a by omega)) (by exact_mod_cast hqa))
  have hLa0' : (0 : ℝ) ≤ ((d.La : ℚ) : ℝ) := by exact_mod_cast hLa0
  have hxq : (d.x : ℝ) ≤ (cn : ℝ) / cd * Real.log q ^ 2 := by
    have : (((d.x : ℚ)) : ℝ) ≤ (((cn : ℚ) * d.La * d.La / (cd : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hxLa
    push_cast at this
    have hcd' : (0 : ℝ) < cd := by exact_mod_cast hcd
    have hc0 : (0 : ℝ) ≤ (cn : ℝ) / cd := by positivity
    have hsq : ((d.La : ℚ) : ℝ) * ((d.La : ℚ) : ℝ) ≤ Real.log q ^ 2 := by nlinarith
    calc (d.x : ℝ) ≤ (cn : ℝ) * ((d.La : ℚ) : ℝ) * ((d.La : ℚ) : ℝ) / cd := this
      _ = (cn : ℝ) / cd * (((d.La : ℚ) : ℝ) * ((d.La : ℚ) : ℝ)) := by ring
      _ ≤ (cn : ℝ) / cd * Real.log q ^ 2 := mul_le_mul_of_nonneg_left hsq hc0
  have hLbq : Real.log q ≤ ((d.Lb : ℚ) : ℝ) := by
    rw [hd.Lb]
    exact (Real.log_le_log (by positivity) (by exact_mod_cast hqb.le)).trans
      (le_logHi b m (by omega) hm)
  obtain ⟨hS, h64, hPc0, hPc, hLb0⟩ := side_of_sideOK hd hside
  obtain ⟨hK1, hK2, hk1, hk2, -, hK10, hk10⟩ := hS.core
  have hB : ((Bq d : ℚ) : ℝ) ≤ base2 d.x d.Pc - kap d.x * Real.log q := by
    unfold Bq
    push_cast
    rw [cast_baseLo, cast_k2]
    have := hS.base hPc0
    have := kap_log_le hS (by omega) hLbq
    linarith
  unfold unifOKP at hU
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hU
  obtain ⟨⟨⟨⟨⟨hP2, hPNP⟩, hlP⟩, hbk⟩, hpe⟩, hpos⟩ := hU
  have hlP' : (0 : ℝ) < ((logLo P0 MP : ℚ) : ℝ) := by exact_mod_cast hlP
  have hloP : ((logLo P0 MP : ℚ) : ℝ) ≤ Real.log (P0 : ℕ) :=
    logLo_le P0 MP (by omega) (by norm_num [MP])
  have hhiP : Real.log (P0 : ℕ) ≤ ((logHi P0 MP : ℚ) : ℝ) :=
    le_logHi P0 MP (by omega) (by norm_num [MP])
  obtain ⟨hbl0, hblb, hbbh⟩ := hS.bet P0 hP2 hloP hhiP hlP'
  have eP : ((P0 : ℚ) : ℝ) = ((P0 : ℕ) : ℝ) := by norm_num
  have hbl : ((betLo (d.x : ℚ) d.s1 d.s2 d.l1 (logHi P0 MP) (P0 : ℚ) : ℚ) : ℝ)
      = betLoR d.x d.s1 d.s2 d.l1 (logHi P0 MP) (P0 : ℕ) := by rw [cast_betLo, eP]
  have hbh : ((betHi (d.x : ℚ) d.s1 d.s2 d.l2 (logLo P0 MP) (P0 : ℚ) : ℚ) : ℝ)
      = betHiR d.x d.s1 d.s2 d.l2 (logLo P0 MP) (P0 : ℕ) := by rw [cast_betHi, eP]
  have hbk' : betP d.x P0 ≤ kap d.x := by
    have : ((betHi (d.x : ℚ) d.s1 d.s2 d.l2 (logLo P0 MP) (P0 : ℚ) : ℚ) : ℝ)
        ≤ ((k1 (d.x : ℚ) d.s1 d.s2 d.l1 : ℚ) : ℝ) := by exact_mod_cast hbk
    rw [hbh, cast_k1] at this
    linarith
  refine ⟨hP2, d.x, hxq, h64, d.Pc, hPc, hbk', ?_⟩
  have hsum : ∑ p ∈ smallPN P0, max 0 (Wp d.x p - betP d.x P0 * Real.log p)
      ≤ ((((primesL.filter (· < P0)).map fun p =>
          pos (wOf d (mkPE p) - betLo (d.x : ℚ) d.s1 d.s2 d.l1 (logHi P0 MP) (P0 : ℚ)
            * (mkPE p).lo)).sum : ℚ) : ℝ) := by
    rw [cast_list_sum_map, list_sum_primes, smallPN_eqP hPNP]
    refine Finset.sum_le_sum fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨hpNP, hp, hpP⟩ := hp
    have hpe' := hpe p (mem_primesL_filter hp hpNP hpP)
    have hWp := Wp_le_wOf (m := m) (a := a) (b := b) hS p hp hpe'
    rw [cast_pos]
    push_cast
    rw [hbl]
    refine max_le_max le_rfl ?_
    have hlo := mkPE_lo_le hp
    have hlo0 : (0 : ℝ) ≤ (((mkPE p).lo : ℚ) : ℝ) := by exact_mod_cast logLo_nonneg p MP
    have : betLoR d.x d.s1 d.s2 d.l1 (logHi P0 MP) (P0 : ℕ) * (((mkPE p).lo : ℚ) : ℝ)
        ≤ betP d.x P0 * Real.log p := mul_le_mul hblb hlo hlo0 (le_trans hbl0 hblb)
    linarith
  have hbq : betP d.x P0 * Real.log q
      ≤ betHiR d.x d.s1 d.s2 d.l2 (logLo P0 MP) (P0 : ℕ) * ((d.Lb : ℚ) : ℝ) :=
    mul_le_mul hbbh hLbq hLq0 (le_trans (le_trans hbl0 hblb) hbbh)
  have hpos' : (0 : ℝ) < ((Bq d - betHi (d.x : ℚ) d.s1 d.s2 d.l2 (logLo P0 MP) (P0 : ℚ) * d.Lb
      - ((primesL.filter (· < P0)).map fun p =>
          pos (wOf d (mkPE p) - betLo (d.x : ℚ) d.s1 d.s2 d.l1 (logHi P0 MP) (P0 : ℚ)
            * (mkPE p).lo)).sum : ℚ) : ℝ) := by exact_mod_cast hpos
  simp only [Rat.cast_sub, Rat.cast_mul] at hpos'
  rw [hbh] at hpos'
  unfold costU
  linarith

/-- **Soundness of the block loop.** -/
theorem goP_sound (cn cd m w P0 hi : ℕ) (hcd : 0 < cd) (hm : 1 ≤ m) :
    ∀ fuel a, 3 ≤ a → goP cn cd m w P0 hi fuel a = true → ∀ q, a ≤ q → q < hi →
      GoodU ((cn : ℝ) / cd) P0 q
  | 0, a, _, h, _, _, _ => by simp [goP] at h
  | fuel + 1, a, ha, h, q, hqa, hqh => by
    rw [goP] at h
    split_ifs at h with hha
    · omega
    simp only [Bool.and_eq_true] at h
    set b := min hi (a + max 1 (a >>> w))
    have hab : a < b := by
      have : 1 ≤ max 1 (a >>> w) := le_max_left _ _
      omega
    rcases lt_or_ge q b with hqb | hqb
    · exact blockOKP_sound cn cd m P0 a b hcd hm ha h.1 q hqa hqb
    · exact goP_sound cn cd m w P0 hi hcd hm fuel b (by omega) h.2 q hqb hqh

/-- **Soundness of a chunk.** -/
theorem checkChunkP_sound {cn cd m w P0 lo hi : ℕ} (h : checkChunkP cn cd m w P0 lo hi = true) :
    ∀ q, lo ≤ q → q < hi → GoodU ((cn : ℝ) / cd) P0 q := by
  simp only [checkChunkP, Bool.and_eq_true, decide_eq_true_eq] at h
  exact goP_sound cn cd m w P0 hi h.1.2 h.1.1.2 _ lo h.1.1.1 h.2

end BachSharp.StepA
