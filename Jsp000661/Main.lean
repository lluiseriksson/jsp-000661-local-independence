import Jsp000661.Defs
import Jsp000661.LowerBound
import Jsp000661.RandomGraph
import Jsp000661.UpperBound1
import Jsp000661.UpperBound2
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# JSP-000661 (Erdős Problem #804) — Main Theorems (Alon–Sudakov 2007)

We assemble the deterministic double-counting lower bound (`LowerBound.lean`) and both finite
probabilistic upper bounds (`UpperBound1.lean`, `UpperBound2.lean`) to prove the full resolution
of Erdős Problem #804 (Alon and Sudakov 2007, *J. Graph Theory* 56(2), 149–157):

1. `erdos_804_alon_sudakov`:
   `∃ c₂ C₂ c₃ C₃ > 0, ∀ᶠ n in atTop,`
   `  c₂ * ((log n)^2 / log (log n)) ≤ f ⌊(log n)^2⌋₊ n ≤ C₂ * (log n)^2 ∧`
   `  c₃ * ((log n)^2 / log (log n)) ≤ f ⌊(log n)^3⌋₊ n ≤ C₃ * ((log n)^2 / log (log n))`.
2. `erdos_804_part_i`: disproof of `∀ ε > 0, ∀ᶠ n, n^(1/2 - ε) ≤ f ⌊(log n)^2⌋₊ n`.
3. `erdos_804_part_ii`: disproof of `∃ c > 0, ∀ᶠ n, c * (log n)^3 ≤ f ⌊(log n)^3⌋₊ n`.
-/

namespace Erdos804

open Filter Real

section ElementaryAnalyticHelpers

/-- Elementary bound `Real.exp 1 ≤ 3`. -/
lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h := Real.exp_one_lt_d9
  linarith

/-- Elementary bound `1 - x ≥ exp (-2 * x)` for `0 ≤ x ≤ 1 / 2` (pure polynomial + Taylor). -/
lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 + 2 * x + (2 * x) ^ 2 / 2 ≤ Real.exp (2 * x) := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 * x by linarith) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at hsum
    linarith
  have hpoly : 1 ≤ (1 - x) * (1 + 2 * x + (2 * x) ^ 2 / 2) := by
    have hcube : 0 ≤ x * (1 - 2 * x ^ 2) := by
      have : 2 * x ^ 2 ≤ 1 / 2 := by nlinarith
      nlinarith
    nlinarith
  have hprod : 1 ≤ (1 - x) * Real.exp (2 * x) :=
    hpoly.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
  have hexp_pos : 0 < Real.exp (2 * x) := Real.exp_pos (2 * x)
  calc Real.exp (-2 * x)
      = (Real.exp (2 * x))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    _ = 1 / Real.exp (2 * x) := (one_div _).symm
    _ ≤ 1 - x := (div_le_iff₀ hexp_pos).mpr (by linarith)

/-- For `x ≥ 0`, `x^k ≤ k! * exp x`. -/
lemma pow_le_factorial_mul_exp {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k ≤ (Nat.factorial k : ℝ) * Real.exp x := by
  have h := Real.pow_div_factorial_le_exp x hx k
  have hpos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hmul := (div_le_iff₀ hpos).mp h
  linarith

/-- Elementary bound `Real.exp (-1) < 1 / 2`. -/
lemma exp_neg_one_lt_half : Real.exp (-1) < 1 / 2 := by
  rw [Real.exp_neg, ← one_div]
  have h2e : (2 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  exact (div_lt_div_iff₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith)

/-- For `L = Real.log n ≥ 10000`, `Real.log n` satisfies `Real.log (Real.log n) ≥ 1`. -/
lemma one_le_log_of_ge_ten {x : ℝ} (hx : 10 ≤ x) : 1 ≤ Real.log x := by
  rw [le_log_iff_exp_le (by linarith)]
  have := exp_one_le_three
  linarith

/-- For `L ≥ 10000`, `Real.log L ≤ L`. -/
lemma log_le_self_of_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ x := by
  have := Real.log_le_sub_one_of_pos hx
  linarith

/-- For `n : ℕ` with `Real.log n ≥ 10000`, `n ≥ 1`. -/
lemma one_le_nat_of_log_ge {n : ℕ} (hL : 10000 ≤ Real.log (n : ℝ)) : 1 ≤ n := by
  by_contra h
  have hn0 : n = 0 := by omega
  subst hn0
  simp at hL
  linarith

/-- Eventually `Real.log (n : ℝ) ≥ M`. -/
lemma eventually_log_ge (M : ℝ) : ∀ᶠ n : ℕ in atTop, M ≤ Real.log (n : ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop M)

end ElementaryAnalyticHelpers

section ExplicitBoundsForLargeN

/-- Uniform Alon–Sudakov lower bound for any `s` with `2 * ⌈log n⌉₊ ≤ s ≤ (log n)^3`
when `log n ≥ 10000`: `(1/30) * ((log n)^2 / log (log n)) ≤ f s n`. -/
lemma explicit_lower_bound {n s : ℕ} (hL : 10000 ≤ Real.log (n : ℝ))
    (hs_lo : 2 * ⌈Real.log (n : ℝ)⌉₊ ≤ s) (hs_hi : (s : ℝ) ≤ (Real.log (n : ℝ)) ^ 3) :
    (1 / 30 : ℝ) * ((Real.log (n : ℝ)) ^ 2 / Real.log (Real.log (n : ℝ))) ≤ (f s n : ℝ) := by
  set L : ℝ := Real.log (n : ℝ)
  set t : ℕ := ⌈L⌉₊
  have hn1 : 1 ≤ n := one_le_nat_of_log_ge hL
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : 0 < L := by linarith
  have hlogL_ge1 : 1 ≤ Real.log L := one_le_log_of_ge_ten (by linarith)
  have hlogL_pos : 0 < Real.log L := by linarith
  have ht_ge_L : L ≤ (t : ℝ) := Nat.le_ceil L
  have ht_ge2 : 2 ≤ t := by
    have : (2 : ℝ) ≤ (t : ℝ) := by linarith
    exact_mod_cast this
  have htm : t ≤ s := by omega
  set k : ℕ := ⌊L / (10 * Real.log L)⌋₊
  set ρ : ℝ := (t : ℝ) ^ 2 / (2 * (Real.exp 1) ^ 2 * (s : ℝ) ^ 2)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by
    have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 2 ≤ s)
    linarith
  have hρ_ge : Real.exp (-5 * Real.log L) ≤ ρ := by
    have he3 : Real.exp 1 ≤ 3 := exp_one_le_three
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hden_pos : 0 < 2 * (Real.exp 1) ^ 2 * (s : ℝ) ^ 2 := by positivity
    have hL5_pos : 0 < L ^ 5 := by positivity
    have hexp_eq : Real.exp (-5 * Real.log L) = (L ^ 5)⁻¹ := by
      have : -5 * Real.log L = -((5 : ℕ) * Real.log L) := by push_cast; ring
      rw [this, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hL_pos]
    rw [hexp_eq, inv_eq_one_div, div_le_div_iff₀ hL5_pos hden_pos, one_mul]
    have hs2 : (s : ℝ) ^ 2 ≤ L ^ 6 := by nlinarith [hs_hi]
    have ht2 : L ^ 2 ≤ (t : ℝ) ^ 2 := by nlinarith [ht_ge_L]
    have he2 : (Real.exp 1) ^ 2 ≤ 9 := by nlinarith [he3]
    have h1 : 2 * (Real.exp 1) ^ 2 * (s : ℝ) ^ 2 ≤ 18 * L ^ 6 := by nlinarith
    have h2 : 18 * L ^ 6 ≤ L ^ 7 := by nlinarith [pow_nonneg hL_pos.le 6]
    have h3 : L ^ 7 ≤ (t : ℝ) ^ 2 * L ^ 5 := by
      have : L ^ 7 = L ^ 2 * L ^ 5 := by ring
      rw [this]
      nlinarith [pow_nonneg hL_pos.le 5]
    linarith
  have hbound : (s : ℝ) ≤ (n : ℝ) * ρ ^ k := by
    have hk_le : (k : ℝ) ≤ L / (10 * Real.log L) := Nat.floor_le (by positivity)
    have h5k : 5 * (k : ℝ) * Real.log L ≤ L / 2 := by
      have h10 : (0 : ℝ) < 10 * Real.log L := by positivity
      have := mul_le_mul_of_nonneg_right hk_le h10.le
      rw [div_mul_cancel₀ _ h10.ne'] at this
      linarith
    have hρk : Real.exp (-L / 2) ≤ ρ ^ k := by
      calc Real.exp (-L / 2)
          ≤ Real.exp ((k : ℝ) * (-5 * Real.log L)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (-5 * Real.log L)) ^ k := by rw [Real.exp_nat_mul]
        _ ≤ ρ ^ k := pow_le_pow_left₀ (Real.exp_pos _).le hρ_ge k
    have hn_eq : (n : ℝ) = Real.exp L := (Real.exp_log hn_pos).symm
    have hprod : Real.exp (L / 2) ≤ (n : ℝ) * ρ ^ k := by
      calc Real.exp (L / 2)
          = Real.exp L * Real.exp (-L / 2) := by rw [← Real.exp_add]; congr 1; ring
        _ = (n : ℝ) * Real.exp (-L / 2) := by rw [hn_eq]
        _ ≤ (n : ℝ) * ρ ^ k := by gcongr
    have hs_le_exp : (s : ℝ) ≤ Real.exp (L / 2) := by
      have h4 := pow_le_factorial_mul_exp (show (0 : ℝ) ≤ L / 2 by linarith) 4
      have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [hfac] at h4
      have hL3 : L ^ 3 ≤ (L / 2) ^ 4 / 24 := by
        have : L ^ 3 * 384 ≤ L ^ 4 := by nlinarith [pow_nonneg hL_pos.le 3]
        linarith
      linarith
    exact hs_le_exp.trans hprod
  have hf_ge : (k + 1) * (t / 2) ≤ f s n := by
    apply le_f_of_forall htm
    intro G hG
    exact alon_sudakov_lower_bound ht_ge2 hs_lo hG hbound
  have hcast : (((k + 1) * (t / 2) : ℕ) : ℝ) ≤ (f s n : ℝ) := by exact_mod_cast hf_ge
  have hk1 : L / (10 * Real.log L) ≤ (k : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have ht2 : L / 3 ≤ ((t / 2 : ℕ) : ℝ) := by
    have hdiv : t ≤ 2 * (t / 2) + 1 := by omega
    have hdiv_r : (t : ℝ) ≤ 2 * ((t / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hdiv
    linarith
  have hmul : (1 / 30 : ℝ) * (L ^ 2 / Real.log L) ≤ ((k : ℝ) + 1) * ((t / 2 : ℕ) : ℝ) := by
    have h1 : (L / (10 * Real.log L)) * (L / 3) ≤ ((k : ℝ) + 1) * ((t / 2 : ℕ) : ℝ) := by
      gcongr
    have h2 : (L / (10 * Real.log L)) * (L / 3) = (1 / 30 : ℝ) * (L ^ 2 / Real.log L) := by
      field_simp [hlogL_pos.ne']
      ring
    linarith
  have hcast_eq : (((k + 1) * (t / 2) : ℕ) : ℝ) = ((k : ℝ) + 1) * ((t / 2 : ℕ) : ℝ) := by
    push_cast; ring
  linarith

/-- Explicit upper bound for `s = ⌊(log n)^2⌋₊` when `log n ≥ 10000`:
`f ⌊(log n)^2⌋₊ n ≤ 5001 * (log n)^2`. -/
lemma explicit_upper_bound1 {n : ℕ} (hL : 10000 ≤ Real.log (n : ℝ)) :
    (f ⌊(Real.log (n : ℝ)) ^ 2⌋₊ n : ℝ) ≤ 5001 * (Real.log (n : ℝ)) ^ 2 := by
  set L : ℝ := Real.log (n : ℝ)
  set s : ℕ := ⌊L ^ 2⌋₊
  set t : ℕ := ⌈L⌉₊
  set L_e : ℕ := ⌊(s : ℝ) ^ 2 / (3 * (t : ℝ))⌋₊
  set p : ℝ := 1 / (1000 * L)
  set K : ℕ := ⌈5000 * L ^ 2⌉₊
  have hn1 : 1 ≤ n := one_le_nat_of_log_ge hL
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : 0 < L := by linarith
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hs_le : (s : ℝ) ≤ L ^ 2 := Nat.floor_le (by positivity)
  have hs_ge : L ^ 2 - 1 ≤ (s : ℝ) := (Nat.sub_one_lt_floor (L ^ 2)).le
  have hs_ge99 : (99 / 100 : ℝ) * L ^ 2 ≤ (s : ℝ) := by nlinarith
  have ht_ge : L ≤ (t : ℝ) := Nat.le_ceil L
  have ht_le : (t : ℝ) ≤ L + 1 := (Nat.ceil_lt_add_one hL_pos.le).le
  have ht_le101 : (t : ℝ) ≤ (101 / 100 : ℝ) * L := by linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by nlinarith
  have hLe_le : (L_e : ℝ) ≤ (s : ℝ) ^ 2 / (3 * (t : ℝ)) := Nat.floor_le (by positivity)
  have hLe_ge : (s : ℝ) ^ 2 / (3 * (t : ℝ)) - 1 ≤ (L_e : ℝ) := (Nat.sub_one_lt_floor _).le
  have hLe_ge_quarter : (s : ℝ) ^ 2 / (4 * (t : ℝ)) ≤ (L_e : ℝ) := by
    have hdiff : (s : ℝ) ^ 2 / (3 * (t : ℝ)) - (s : ℝ) ^ 2 / (4 * (t : ℝ)) =
        (s : ℝ) ^ 2 / (12 * (t : ℝ)) := by field_simp [ht_pos.ne']; ring
    have hge1 : 1 ≤ (s : ℝ) ^ 2 / (12 * (t : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hs2 : (99 / 100 : ℝ) ^ 2 * L ^ 4 ≤ (s : ℝ) ^ 2 := by
        nlinarith only [hs_ge99, hL_pos]
      have hL2 : 10000 * L ≤ L ^ 2 := by nlinarith only [hL]
      have hL4 : 10000 * L ^ 2 ≤ L ^ 4 := by
        have hsq : L ^ 4 = L ^ 2 * L ^ 2 := by ring
        rw [hsq]
        nlinarith only [hL, hL2]
      nlinarith only [hs2, hL2, hL4, ht_le101, hL]
    linarith only [hdiff, hge1, hLe_ge]
  have hLe_ge_L3 : (3 / 10 : ℝ) * L ^ 3 ≤ (L_e : ℝ) := by
    have h1 : (3 / 10 : ℝ) * L ^ 3 + 1 ≤ (s : ℝ) ^ 2 / (3 * (t : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hs2 : (99 / 100 : ℝ) ^ 2 * L ^ 4 ≤ (s : ℝ) ^ 2 := by
        nlinarith only [hs_ge99, hL_pos]
      have hprod : ((3 / 10 : ℝ) * L ^ 3 + 1) * (3 * (t : ℝ)) ≤
          ((3 / 10 : ℝ) * L ^ 3 + 1) * (3 * ((101 / 100 : ℝ) * L)) := by gcongr
      have hL3 : 10000 ≤ L ^ 3 := by nlinarith only [hL, sq_nonneg L]
      have hL4_gap : ((3 / 10 : ℝ) * L ^ 3 + 1) * (3 * ((101 / 100 : ℝ) * L)) ≤
          (99 / 100 : ℝ) ^ 2 * L ^ 4 := by
        have h303 : 3 * ((101 / 100 : ℝ) * L) ≤ (99 / 100 : ℝ) ^ 2 * L ^ 4 -
            (3 / 10 : ℝ) * L ^ 3 * (3 * ((101 / 100 : ℝ) * L)) := by
          have hcoef : (711 / 10000 : ℝ) * L ^ 4 =
              (99 / 100 : ℝ) ^ 2 * L ^ 4 - (3 / 10 : ℝ) * L ^ 3 * (3 * ((101 / 100 : ℝ) * L)) := by
            ring
          rw [← hcoef]
          have : 1000 * L ≤ L ^ 4 := by
            have hL2 : 10000 * L ≤ L ^ 2 := by nlinarith only [hL]
            nlinarith only [hL, hL2, sq_nonneg L]
          linarith only [this, hL]
        linarith only [h303]
      linarith only [hprod, hL4_gap, hs2]
    linarith only [h1, hLe_ge]
  have hLe_pos : 1 ≤ L_e := by
    have hL3 : 10000 ≤ L ^ 3 := by nlinarith only [hL, sq_nonneg L]
    have : (1 : ℝ) ≤ (L_e : ℝ) := by linarith only [hLe_ge_L3, hL3]
    exact_mod_cast this
  have hK_ge : 5000 * L ^ 2 ≤ (K : ℝ) := Nat.le_ceil _
  have hK_le : (K : ℝ) ≤ 5000 * L ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hK_pos : 1 ≤ K := by
    have : (1 : ℝ) ≤ (K : ℝ) := by nlinarith only [hK_ge, hL]
    exact_mod_cast this
  -- Hypothesis 1: Turán inequality `t * (2 * L_e + s) ≤ s^2`.
  have hturan : (t : ℝ) * (2 * (L_e : ℝ) + (s : ℝ)) ≤ (s : ℝ) ^ 2 := by
    have h1 : (t : ℝ) * (2 * (L_e : ℝ)) ≤ (2 / 3 : ℝ) * (s : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hLe_le (show (0 : ℝ) ≤ 2 * (t : ℝ) by positivity)
      have hR : 2 * (t : ℝ) * ((s : ℝ) ^ 2 / (3 * (t : ℝ))) = (2 / 3 : ℝ) * (s : ℝ) ^ 2 := by
        field_simp [ht_pos.ne']
      linarith only [hmul, hR]
    have h2 : (t : ℝ) * (s : ℝ) ≤ (1 / 3 : ℝ) * (s : ℝ) ^ 2 := by
      have h3t : 3 * (t : ℝ) ≤ (s : ℝ) := by nlinarith only [ht_le101, hs_ge99, hL]
      nlinarith only [h3t, hs_pos]
    linarith only [h1, h2]
  -- Hypothesis 2: Dense-subset union bound `< 1 / 2`.
  have hbad1 : (n : ℝ) ^ s * (Real.exp 1 * (s : ℝ) ^ 2 * p / (2 * (L_e : ℝ))) ^ L_e < 1 / 2 := by
    have hbase : Real.exp 1 * (s : ℝ) ^ 2 * p / (2 * (L_e : ℝ)) ≤ Real.exp (-4) := by
      have h1 : Real.exp 1 * (s : ℝ) ^ 2 * p / (2 * (L_e : ℝ)) ≤
          Real.exp 1 * (s : ℝ) ^ 2 * p / (2 * ((s : ℝ) ^ 2 / (4 * (t : ℝ)))) := by
        gcongr
      have h2 : Real.exp 1 * (s : ℝ) ^ 2 * p / (2 * ((s : ℝ) ^ 2 / (4 * (t : ℝ)))) =
          2 * Real.exp 1 * (t : ℝ) * p := by
        field_simp [hs_pos.ne', ht_pos.ne']
        ring
      have h3 : 2 * Real.exp 1 * (t : ℝ) * p ≤ 1 / 100 := by
        have he3 : Real.exp 1 ≤ 3 := exp_one_le_three
        have htp : (t : ℝ) * p ≤ 101 / 100000 := by
          dsimp only [p]
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          linarith only [ht_le101]
        nlinarith only [he3, htp, Real.exp_pos 1, ht_pos, hp0]
      have h4 : (1 / 100 : ℝ) ≤ Real.exp (-4) := by
        rw [Real.exp_neg, ← one_div]
        have he4 : Real.exp 4 ≤ 100 := by
          have : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
          rw [this]
          have he3 : Real.exp 1 ≤ 3 := exp_one_le_three
          have hpow : (Real.exp 1) ^ 4 ≤ 3 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he3 4
          linarith only [hpow, show (3 : ℝ) ^ 4 = 81 by norm_num]
        exact one_div_le_one_div_of_le (Real.exp_pos 4) he4
      linarith only [h1, h2, h3, h4]
    have hbase_nn : 0 ≤ Real.exp 1 * (s : ℝ) ^ 2 * p / (2 * (L_e : ℝ)) := by positivity
    have hns : (n : ℝ) ^ s ≤ Real.exp (L ^ 3) := by
      rw [← Real.exp_log hn_pos, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      calc (s : ℝ) * L ≤ L ^ 2 * L := mul_le_mul_of_nonneg_right hs_le hL_pos.le
        _ = L ^ 3 := by ring
    calc (n : ℝ) ^ s * (Real.exp 1 * (s : ℝ) ^ 2 * p / (2 * (L_e : ℝ))) ^ L_e
        ≤ Real.exp (L ^ 3) * (Real.exp (-4)) ^ L_e := by
          gcongr
      _ = Real.exp (L ^ 3 - 4 * (L_e : ℝ)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1; ring
      _ ≤ Real.exp (-1) := by
          apply Real.exp_le_exp.mpr
          have hL3 : 5 ≤ L ^ 3 := by nlinarith only [hL, sq_nonneg L]
          linarith only [hLe_ge_L3, hL3]
      _ < 1 / 2 := exp_neg_one_lt_half
  -- Hypothesis 3: Large-independent-set union bound `< 1 / 2`.
  have hbad2 : ((n : ℝ) * Real.exp (-p * ((K : ℝ) - 1) / 2)) ^ K < 1 / 2 := by
    have hinner : (n : ℝ) * Real.exp (-p * ((K : ℝ) - 1) / 2) ≤ Real.exp (-L) := by
      have hexp_le : -p * ((K : ℝ) - 1) / 2 ≤ -2 * L := by
        dsimp only [p]
        have hKm : 4000 * L ^ 2 ≤ (K : ℝ) - 1 := by nlinarith only [hK_ge, hL]
        have hdiv : 2 * L ≤ (1 / (1000 * L)) * ((K : ℝ) - 1) / 2 := by
          have heq : (1 / (1000 * L)) * (4000 * L ^ 2) / 2 = 2 * L := by
            field_simp [hL_pos.ne']
            ring
          have hmono : (1 / (1000 * L)) * (4000 * L ^ 2) / 2 ≤
              (1 / (1000 * L)) * ((K : ℝ) - 1) / 2 := by gcongr
          linarith only [heq, hmono]
        linarith only [hdiv]
      calc (n : ℝ) * Real.exp (-p * ((K : ℝ) - 1) / 2)
          = Real.exp L * Real.exp (-p * ((K : ℝ) - 1) / 2) := by rw [Real.exp_log hn_pos]
        _ ≤ Real.exp L * Real.exp (-2 * L) := by gcongr
        _ = Real.exp (-L) := by rw [← Real.exp_add]; congr 1; ring
    have hinner_nn : 0 ≤ (n : ℝ) * Real.exp (-p * ((K : ℝ) - 1) / 2) := by positivity
    calc ((n : ℝ) * Real.exp (-p * ((K : ℝ) - 1) / 2)) ^ K
        ≤ (Real.exp (-L)) ^ K := pow_le_pow_left₀ hinner_nn hinner K
      _ ≤ Real.exp (-L) := by
          have hle1 : Real.exp (-L) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hL])
          exact pow_le_of_le_one (Real.exp_pos _).le hle1 (by omega)
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith only [hL])
      _ < 1 / 2 := exp_neg_one_lt_half
  have hf_le : f s n ≤ K :=
    f_le_of_exists (exists_graph_turan_regime hp0 hp1 hK_pos hLe_pos hturan hbad1 hbad2)
  have hcast : (f s n : ℝ) ≤ (K : ℝ) := by exact_mod_cast hf_le
  nlinarith only [hcast, hK_le, hL]

/-- Explicit upper bound for `s = ⌊(log n)^3⌋₊` when `log n ≥ 10000`:
`f ⌊(log n)^3⌋₊ n ≤ 41 * ((log n)^2 / log (log n))`. -/
lemma explicit_upper_bound2 {n : ℕ} (hL : 10000 ≤ Real.log (n : ℝ)) :
    (f ⌊(Real.log (n : ℝ)) ^ 3⌋₊ n : ℝ) ≤
      41 * ((Real.log (n : ℝ)) ^ 2 / Real.log (Real.log (n : ℝ))) := by
  set L : ℝ := Real.log (n : ℝ)
  set s : ℕ := ⌊L ^ 3⌋₊
  set t : ℕ := ⌈L⌉₊
  set s₀ : ℕ := s / 2
  set r : ℕ := s / (2 * t)
  set p : ℝ := Real.log L / (8 * L)
  set K : ℕ := ⌈40 * (L ^ 2 / Real.log L)⌉₊
  have hn1 : 1 ≤ n := one_le_nat_of_log_ge hL
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : 0 < L := by linarith
  have hlogL_ge1 : 1 ≤ Real.log L := one_le_log_of_ge_ten (by linarith)
  have hlogL_pos : 0 < Real.log L := by linarith
  have hlogL_le_L : Real.log L ≤ L := log_le_self_of_pos hL_pos
  have hsqrt_ge : 100 ≤ Real.sqrt L := by
    have : (100 : ℝ) = Real.sqrt 10000 := by
      rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]
    exact Real.sqrt_le_sqrt hL
  have hsqrt_pos : 0 < Real.sqrt L := by linarith
  have hp0 : 0 ≤ p := by positivity
  have hp_half : p ≤ 1 / 2 := by
    dsimp only [p]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hp1 : p ≤ 1 := by linarith
  have hs_le : (s : ℝ) ≤ L ^ 3 := Nat.floor_le (by positivity)
  have hs_ge : L ^ 3 - 1 ≤ (s : ℝ) := (Nat.sub_one_lt_floor (L ^ 3)).le
  have ht_ge : L ≤ (t : ℝ) := Nat.le_ceil L
  have ht_le : (t : ℝ) ≤ L + 1 := (Nat.ceil_lt_add_one hL_pos.le).le
  have ht_le2L : (t : ℝ) ≤ 2 * L := by linarith
  have ht_pos_nat : 1 ≤ t := by
    have : (1 : ℝ) ≤ (t : ℝ) := by linarith
    exact_mod_cast this
  have hK_ge : 40 * (L ^ 2 / Real.log L) ≤ (K : ℝ) := Nat.le_ceil _
  have hK_le : (K : ℝ) ≤ 40 * (L ^ 2 / Real.log L) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hL2_div_ge : 1 ≤ L ^ 2 / Real.log L := by
    rw [le_div_iff₀ hlogL_pos]
    nlinarith
  have hK_pos : 1 ≤ K := by
    have : (1 : ℝ) ≤ (K : ℝ) := by linarith
    exact_mod_cast this
  have hs_split : s₀ + r * t ≤ s := by
    have h1 : 2 * s₀ ≤ s := Nat.mul_div_le s 2
    have h2 : 2 * t * r ≤ s := Nat.mul_div_le s (2 * t)
    have h2' : 2 * (r * t) ≤ s := by linarith [show 2 * t * r = 2 * (r * t) by ring]
    omega
  -- Lower bounds on `s₀` and `r`:
  have hs₀_ge : (1 / 4 : ℝ) * L ^ 3 ≤ (s₀ : ℝ) := by
    have hdiv : s ≤ 2 * s₀ + 1 := by omega
    have hdiv_r : (s : ℝ) ≤ 2 * (s₀ : ℝ) + 1 := by exact_mod_cast hdiv
    nlinarith [pow_nonneg hL_pos.le 2]
  have hr_ge : (1 / 5 : ℝ) * L ^ 2 ≤ (r : ℝ) := by
    have hdiv : s < (2 * t) * (r + 1) :=
      Nat.lt_mul_div_succ s (show 0 < 2 * t by omega)
    have hdiv_r : (s : ℝ) ≤ (2 * (t : ℝ)) * ((r : ℝ) + 1) := by exact_mod_cast hdiv.le
    have h2t_le : 2 * (t : ℝ) ≤ (21 / 10 : ℝ) * L := by linarith only [ht_le, hL]
    have hs_ge9 : (9 / 10 : ℝ) * L ^ 3 ≤ (s : ℝ) := by
      have hL3 : 10 ≤ L ^ 3 := by nlinarith only [hL, sq_nonneg L]
      linarith only [hs_ge, hL3]
    have hr1 : (9 / 10 : ℝ) * L ^ 3 ≤ (21 / 10 : ℝ) * L * ((r : ℝ) + 1) := by
      calc (9 / 10 : ℝ) * L ^ 3 ≤ (s : ℝ) := hs_ge9
        _ ≤ 2 * (t : ℝ) * ((r : ℝ) + 1) := hdiv_r
        _ ≤ (21 / 10 : ℝ) * L * ((r : ℝ) + 1) := by gcongr
    nlinarith only [hr1, hL]
  -- Step 1: Lower bound `(1 - p)^t ≥ (Real.sqrt L)⁻¹`.
  have h1mp_pow : (Real.sqrt L)⁻¹ ≤ (1 - p) ^ t := by
    have h2pt : 2 * p * (t : ℝ) ≤ (1 / 2 : ℝ) * Real.log L := by
      dsimp only [p]
      have h1 : 2 * (Real.log L / (8 * L)) * (t : ℝ) ≤ 2 * (Real.log L / (8 * L)) * (2 * L) := by
        gcongr
      have h2 : 2 * (Real.log L / (8 * L)) * (2 * L) = (1 / 2 : ℝ) * Real.log L := by
        field_simp [hL_pos.ne']
        ring
      linarith only [h1, h2]
    have hexp_sqrt : (Real.sqrt L)⁻¹ = Real.exp (-(1 / 2 : ℝ) * Real.log L) := by
      have hsq : (Real.exp ((1 / 2 : ℝ) * Real.log L)) ^ 2 = L := by
        rw [← Real.exp_nat_mul]
        have : ((2 : ℕ) : ℝ) * ((1 / 2 : ℝ) * Real.log L) = Real.log L := by push_cast; ring
        rw [this, Real.exp_log hL_pos]
      have hsqrt_eq : Real.sqrt L = Real.exp ((1 / 2 : ℝ) * Real.log L) := by
        calc Real.sqrt L = Real.sqrt ((Real.exp ((1 / 2 : ℝ) * Real.log L)) ^ 2) := by rw [hsq]
          _ = Real.exp ((1 / 2 : ℝ) * Real.log L) := Real.sqrt_sq (Real.exp_pos _).le
      rw [hsqrt_eq, ← Real.exp_neg]
      congr 1; ring
    rw [hexp_sqrt]
    calc Real.exp (-(1 / 2 : ℝ) * Real.log L)
        ≤ Real.exp ((t : ℝ) * (-2 * p)) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (-2 * p)) ^ t := by rw [Real.exp_nat_mul]
      _ ≤ (1 - p) ^ t := pow_le_pow_left₀ (Real.exp_pos _).le
          (exp_neg_two_mul_le_one_sub hp0 hp_half) t
  -- Step 2: Single-iteration greedy factor `((s + 1)^t * (1 - (1 - p)^t)^s₀) ≤ exp(-(1/8) L^2 √L)`.
  have hstep_factor : ((s : ℝ) + 1) ^ t * (1 - (1 - p) ^ t) ^ s₀ ≤
      Real.exp (-(1 / 8 : ℝ) * L ^ 2 * Real.sqrt L) := by
    have h1 : ((s : ℝ) + 1) ^ t ≤ Real.exp (8 * L * Real.log L) := by
      have hs1_pos : 0 < (s : ℝ) + 1 := by positivity
      have hs1_le : (s : ℝ) + 1 ≤ L ^ 4 := by nlinarith [pow_nonneg hL_pos.le 3]
      have hlog_s1 : Real.log ((s : ℝ) + 1) ≤ 4 * Real.log L := by
        calc Real.log ((s : ℝ) + 1)
            ≤ Real.log (L ^ 4) := Real.log_le_log hs1_pos hs1_le
          _ = 4 * Real.log L := by rw [Real.log_pow]; norm_num
      calc ((s : ℝ) + 1) ^ t
          = (Real.exp (Real.log ((s : ℝ) + 1))) ^ t := by rw [Real.exp_log hs1_pos]
        _ = Real.exp ((t : ℝ) * Real.log ((s : ℝ) + 1)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp ((2 * L) * (4 * Real.log L)) := by
            apply Real.exp_le_exp.mpr
            have hlog_nn : 0 ≤ Real.log ((s : ℝ) + 1) :=
              Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) s])
            exact mul_le_mul ht_le2L hlog_s1 hlog_nn (by positivity)
        _ = Real.exp (8 * L * Real.log L) := by congr 1; ring
    have h2 : (1 - (1 - p) ^ t) ^ s₀ ≤ Real.exp (-(1 / 4 : ℝ) * L ^ 2 * Real.sqrt L) := by
      have h1mp_nn : 0 ≤ 1 - p := by linarith
      have h1mp_le1 : 1 - p ≤ 1 := by linarith
      have hbase_nn : 0 ≤ 1 - (1 - p) ^ t := by
        have : (1 - p) ^ t ≤ 1 := pow_le_one₀ h1mp_nn h1mp_le1
        linarith
      have hbase_le : 1 - (1 - p) ^ t ≤ Real.exp (-(Real.sqrt L)⁻¹) := by
        have := Real.add_one_le_exp (-(Real.sqrt L)⁻¹)
        linarith [h1mp_pow]
      have hs₀_inv : (1 / 4 : ℝ) * L ^ 2 * Real.sqrt L ≤ (s₀ : ℝ) * (Real.sqrt L)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hsqrt_pos]
        have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
        have hL_eq : (1 / 4 : ℝ) * L ^ 2 * Real.sqrt L * Real.sqrt L = (1 / 4 : ℝ) * L ^ 3 := by
          calc (1 / 4 : ℝ) * L ^ 2 * Real.sqrt L * Real.sqrt L
              = (1 / 4 : ℝ) * L ^ 2 * (Real.sqrt L * Real.sqrt L) := by ring
            _ = (1 / 4 : ℝ) * L ^ 2 * L := by rw [hsq]
            _ = (1 / 4 : ℝ) * L ^ 3 := by ring
        linarith
      calc (1 - (1 - p) ^ t) ^ s₀
          ≤ (Real.exp (-(Real.sqrt L)⁻¹)) ^ s₀ := pow_le_pow_left₀ hbase_nn hbase_le s₀
        _ = Real.exp ((s₀ : ℝ) * (-(Real.sqrt L)⁻¹)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (-(1 / 4 : ℝ) * L ^ 2 * Real.sqrt L) := by
            apply Real.exp_le_exp.mpr
            linarith
    calc ((s : ℝ) + 1) ^ t * (1 - (1 - p) ^ t) ^ s₀
        ≤ Real.exp (8 * L * Real.log L) * Real.exp (-(1 / 4 : ℝ) * L ^ 2 * Real.sqrt L) := by
          have h1mp_nn : 0 ≤ 1 - p := by linarith
          have h1mp_le1 : 1 - p ≤ 1 := by linarith
          have hbase_nn : 0 ≤ 1 - (1 - p) ^ t := by
            have : (1 - p) ^ t ≤ 1 := pow_le_one₀ h1mp_nn h1mp_le1
            linarith
          gcongr
      _ = Real.exp (8 * L * Real.log L - (1 / 4 : ℝ) * L ^ 2 * Real.sqrt L) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(1 / 8 : ℝ) * L ^ 2 * Real.sqrt L) := by
          apply Real.exp_le_exp.mpr
          have h8 : 8 * L * Real.log L ≤ 8 * L ^ 2 := by nlinarith only [hlogL_le_L, hL_pos]
          have h12 : 8 * L ^ 2 ≤ (1 / 8 : ℝ) * L ^ 2 * Real.sqrt L := by
            nlinarith only [hsqrt_ge, sq_nonneg L]
          linarith only [h8, h12]
  -- Step 3: Combine `r` iterations and `n^s`.
  have hbad1 : (n : ℝ) ^ s * (((s : ℝ) + 1) ^ t * (1 - (1 - p) ^ t) ^ s₀) ^ r < 1 / 2 := by
    have hns : (n : ℝ) ^ s ≤ Real.exp (L ^ 4) := by
      rw [← Real.exp_log hn_pos, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      calc (s : ℝ) * L ≤ L ^ 3 * L := mul_le_mul_of_nonneg_right hs_le hL_pos.le
        _ = L ^ 4 := by ring
    have hfac_nn : 0 ≤ ((s : ℝ) + 1) ^ t * (1 - (1 - p) ^ t) ^ s₀ := by
      have h1mp_nn : 0 ≤ 1 - p := by linarith only [hp1]
      have h1mp_le1 : 1 - p ≤ 1 := by linarith only [hp0]
      have hbase_nn : 0 ≤ 1 - (1 - p) ^ t := by
        have : (1 - p) ^ t ≤ 1 := pow_le_one₀ h1mp_nn h1mp_le1
        linarith only [this]
      positivity
    have hr_pow : (((s : ℝ) + 1) ^ t * (1 - (1 - p) ^ t) ^ s₀) ^ r ≤
        Real.exp (-(1 / 40 : ℝ) * L ^ 4 * Real.sqrt L) := by
      calc (((s : ℝ) + 1) ^ t * (1 - (1 - p) ^ t) ^ s₀) ^ r
          ≤ (Real.exp (-(1 / 8 : ℝ) * L ^ 2 * Real.sqrt L)) ^ r :=
            pow_le_pow_left₀ hfac_nn hstep_factor r
        _ = Real.exp ((r : ℝ) * (-(1 / 8 : ℝ) * L ^ 2 * Real.sqrt L)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (-(1 / 40 : ℝ) * L ^ 4 * Real.sqrt L) := by
            apply Real.exp_le_exp.mpr
            have hmul : (1 / 5 : ℝ) * L ^ 2 * ((1 / 8 : ℝ) * L ^ 2 * Real.sqrt L) ≤
                (r : ℝ) * ((1 / 8 : ℝ) * L ^ 2 * Real.sqrt L) := by gcongr
            linarith only [hmul]
    calc (n : ℝ) ^ s * (((s : ℝ) + 1) ^ t * (1 - (1 - p) ^ t) ^ s₀) ^ r
        ≤ Real.exp (L ^ 4) * Real.exp (-(1 / 40 : ℝ) * L ^ 4 * Real.sqrt L) := by gcongr
      _ = Real.exp (L ^ 4 - (1 / 40 : ℝ) * L ^ 4 * Real.sqrt L) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-1) := by
          apply Real.exp_le_exp.mpr
          have h40 : 2 * L ^ 4 ≤ (1 / 40 : ℝ) * L ^ 4 * Real.sqrt L := by
            have hL4_nn : (0 : ℝ) ≤ L ^ 4 := pow_nonneg hL_pos.le 4
            nlinarith only [hsqrt_ge, hL4_nn]
          have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ (by linarith only [hL])
          linarith only [h40, hL4]
      _ < 1 / 2 := exp_neg_one_lt_half
  -- Step 4: Large independent set union bound `< 1 / 2`.
  have hbad2 : ((n : ℝ) * Real.exp (-p * ((K : ℝ) - 1) / 2)) ^ K < 1 / 2 := by
    have hinner : (n : ℝ) * Real.exp (-p * ((K : ℝ) - 1) / 2) ≤ Real.exp (-L) := by
      have hexp_le : -p * ((K : ℝ) - 1) / 2 ≤ -2 * L := by
        dsimp only [p]
        have hKm : 32 * (L ^ 2 / Real.log L) ≤ (K : ℝ) - 1 := by linarith only [hK_ge, hL2_div_ge]
        have hdiv : 2 * L ≤ (Real.log L / (8 * L)) * ((K : ℝ) - 1) / 2 := by
          have heq : (Real.log L / (8 * L)) * (32 * (L ^ 2 / Real.log L)) / 2 = 2 * L := by
            field_simp [hL_pos.ne', hlogL_pos.ne']
            ring
          have hmono : (Real.log L / (8 * L)) * (32 * (L ^ 2 / Real.log L)) / 2 ≤
              (Real.log L / (8 * L)) * ((K : ℝ) - 1) / 2 := by gcongr
          linarith only [heq, hmono]
        linarith only [hdiv]
      calc (n : ℝ) * Real.exp (-p * ((K : ℝ) - 1) / 2)
          = Real.exp L * Real.exp (-p * ((K : ℝ) - 1) / 2) := by rw [Real.exp_log hn_pos]
        _ ≤ Real.exp L * Real.exp (-2 * L) := by gcongr
        _ = Real.exp (-L) := by rw [← Real.exp_add]; congr 1; ring
    have hinner_nn : 0 ≤ (n : ℝ) * Real.exp (-p * ((K : ℝ) - 1) / 2) := by positivity
    calc ((n : ℝ) * Real.exp (-p * ((K : ℝ) - 1) / 2)) ^ K
        ≤ (Real.exp (-L)) ^ K := pow_le_pow_left₀ hinner_nn hinner K
      _ ≤ Real.exp (-L) := by
          have hle1 : Real.exp (-L) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hL])
          exact pow_le_of_le_one (Real.exp_pos _).le hle1 (by omega)
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith only [hL])
      _ < 1 / 2 := exp_neg_one_lt_half
  have hf_le : f s n ≤ K :=
    f_le_of_exists (exists_graph_greedy_regime ht_pos_nat hK_pos hp0 hp1 hs_split hbad1 hbad2)
  have hcast : (f s n : ℝ) ≤ (K : ℝ) := by exact_mod_cast hf_le
  linarith only [hcast, hK_le, hL2_div_ge]

end ExplicitBoundsForLargeN

section MainTheorems

/-- **Alon–Sudakov Theorem (2007, *J. Graph Theory* 56(2), 149–157) for Erdős Problem #804
(`JSP-000661`):**
$$\frac{(\log n)^2}{\log \log n} \ll f(\lfloor (\log n)^2 \rfloor, n) \ll (\log n)^2$$
and
$$f(\lfloor (\log n)^3 \rfloor, n) \asymp \frac{(\log n)^2}{\log \log n}.$$ -/
theorem erdos_804_alon_sudakov :
    ∃ c₂ C₂ c₃ C₃ : ℝ, 0 < c₂ ∧ 0 < C₂ ∧ 0 < c₃ ∧ 0 < C₃ ∧
    ∀ᶠ n : ℕ in atTop,
      c₂ * ((Real.log n) ^ 2 / Real.log (Real.log n)) ≤ f ⌊(Real.log n) ^ 2⌋₊ n ∧
      (f ⌊(Real.log n) ^ 2⌋₊ n : ℝ) ≤ C₂ * (Real.log n) ^ 2 ∧
      c₃ * ((Real.log n) ^ 2 / Real.log (Real.log n)) ≤ f ⌊(Real.log n) ^ 3⌋₊ n ∧
      (f ⌊(Real.log n) ^ 3⌋₊ n : ℝ) ≤ C₃ * ((Real.log n) ^ 2 / Real.log (Real.log n)) := by
  refine ⟨1 / 30, 5001, 1 / 30, 41, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  filter_upwards [eventually_log_ge 10000] with n hL
  set L : ℝ := Real.log (n : ℝ)
  have ht_le : (⌈L⌉₊ : ℝ) ≤ L + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hs2_ge : L ^ 2 - 1 ≤ (⌊L ^ 2⌋₊ : ℝ) := (Nat.sub_one_lt_floor (L ^ 2)).le
  have hs2_le : (⌊L ^ 2⌋₊ : ℝ) ≤ L ^ 2 := Nat.floor_le (by positivity)
  have hs3_ge : L ^ 3 - 1 ≤ (⌊L ^ 3⌋₊ : ℝ) := (Nat.sub_one_lt_floor (L ^ 3)).le
  have hs3_le : (⌊L ^ 3⌋₊ : ℝ) ≤ L ^ 3 := Nat.floor_le (by positivity)
  have h2t_s2 : 2 * ⌈L⌉₊ ≤ ⌊L ^ 2⌋₊ := by
    have : (2 * ⌈L⌉₊ : ℝ) ≤ (⌊L ^ 2⌋₊ : ℝ) := by nlinarith only [ht_le, hs2_ge, hL]
    exact_mod_cast this
  have h2t_s3 : 2 * ⌈L⌉₊ ≤ ⌊L ^ 3⌋₊ := by
    have : (2 * ⌈L⌉₊ : ℝ) ≤ (⌊L ^ 3⌋₊ : ℝ) := by
      have hL2 : 10000 * L ≤ L ^ 2 := by nlinarith only [hL]
      nlinarith only [ht_le, hs3_ge, hL, hL2]
    exact_mod_cast this
  refine ⟨?_, explicit_upper_bound1 hL, ?_, explicit_upper_bound2 hL⟩
  · exact explicit_lower_bound hL h2t_s2 (by nlinarith)
  · exact explicit_lower_bound hL h2t_s3 hs3_le

/-- **Disproof of Erdős–Hajnal Question (i) (`JSP-000661`, Erdős Problem #804):**
It is false that `f ⌊(log n)^2⌋₊ n ≥ n^(1/2 - ε)` eventually for every `ε > 0`. -/
theorem erdos_804_part_i :
    ¬ ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (1 / 2 - ε : ℝ) ≤ f ⌊(Real.log n) ^ 2⌋₊ n := by
  intro hall
  have h14 := hall (1 / 4) (by norm_num)
  have hcomb : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (1 / 2 - 1 / 4 : ℝ) ≤ (f ⌊(Real.log n) ^ 2⌋₊ n : ℝ) ∧
      2000000 ≤ Real.log (n : ℝ) :=
    h14.and (eventually_log_ge 2000000)
  obtain ⟨n, hlo, hL⟩ := hcomb.exists
  have hup := explicit_upper_bound1 (show 10000 ≤ Real.log (n : ℝ) by linarith)
  set L : ℝ := Real.log (n : ℝ)
  have hn1 : 1 ≤ n := one_le_nat_of_log_ge (by linarith)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpow : (n : ℝ) ^ (1 / 2 - 1 / 4 : ℝ) = Real.exp (L / 4) := by
    rw [Real.rpow_def_of_pos hn_pos]
    congr 1; ring
  rw [hrpow] at hlo
  have hexp3 := pow_le_factorial_mul_exp (show (0 : ℝ) ≤ L / 4 by linarith) 3
  have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hfac] at hexp3
  -- `(L/4)^3 / 6 = L^3 / 384 > 5001 * L^2` since `L ≥ 2000000 > 5001 * 384 = 1920384`.
  nlinarith [sq_nonneg L]

/-- **Disproof of Erdős–Hajnal Question (ii) (`JSP-000661`, Erdős Problem #804):**
It is false that `f ⌊(log n)^3⌋₊ n ≫ (log n)^3`. -/
theorem erdos_804_part_ii :
    ¬ ∃ c > 0, ∀ᶠ n : ℕ in atTop, c * (Real.log n) ^ 3 ≤ f ⌊(Real.log n) ^ 3⌋₊ n := by
  rintro ⟨c, hc, hev⟩
  have hcomb : ∀ᶠ n : ℕ in atTop,
      c * (Real.log n) ^ 3 ≤ (f ⌊(Real.log n) ^ 3⌋₊ n : ℝ) ∧
      max 10000 (42 / c) ≤ Real.log (n : ℝ) :=
    hev.and (eventually_log_ge (max 10000 (42 / c)))
  obtain ⟨n, hlo, hLmax⟩ := hcomb.exists
  have hL1 : 10000 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hLmax
  have hL2 : 42 / c ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hLmax
  have hup := explicit_upper_bound2 hL1
  set L : ℝ := Real.log (n : ℝ)
  have hlogL_ge1 : 1 ≤ Real.log L := one_le_log_of_ge_ten (by linarith)
  have hlogL_pos : 0 < Real.log L := by linarith
  have h41 : 41 * (L ^ 2 / Real.log L) ≤ 41 * L ^ 2 := by
    have : L ^ 2 / Real.log L ≤ L ^ 2 := div_le_self (by positivity) hlogL_ge1
    linarith
  have hcL : 42 ≤ c * L := by
    have h := (div_le_iff₀ hc).mp hL2
    linarith
  have hL2_pos : 0 < L ^ 2 := by positivity
  have hstrict : 41 * L ^ 2 < c * L ^ 3 := by
    have : c * L ^ 3 = (c * L) * L ^ 2 := by ring
    rw [this]
    nlinarith
  linarith

end MainTheorems

end Erdos804
