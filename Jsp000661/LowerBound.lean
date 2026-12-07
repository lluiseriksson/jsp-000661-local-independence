import Jsp000661.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic

/-!
# JSP-000661 (Erdős Problem #804) — Deterministic Lower Bound (Alon–Sudakov Theorem 2.2)

We prove the deterministic double-counting lower bound of Alon and Sudakov (2007, Theorem 2.2):
if `2 * t ≤ s ≤ n` and every `s`-vertex induced subgraph of `G` on `Fin n` has an independent set
of size at least `t` (with `t ≥ 2`), then for every `r ≥ 1` satisfying
`n * (t^2 / (2 * e^2 * s^2))^(r - 1) ≥ s`, the graph `G` contains an independent set of size at
least `r * (t / 2)`.

In particular, for both `m = ⌊(log n)^2⌋₊` and `m = ⌊(log n)^3⌋₊`,
`f m n ≥ c * (log n)^2 / log (log n)` for all sufficiently large `n`.
-/

namespace Erdos804

open Real Finset

section BinomialHelpers

/-- Elementary factorial-exponential bound: `t^t / t! ≤ (exp 1)^t`. -/
lemma pow_div_factorial_le_exp_pow (t : ℕ) :
    (t : ℝ) ^ t / (Nat.factorial t : ℝ) ≤ (Real.exp 1) ^ t := by
  have h1 : (t : ℝ) ^ t / (Nat.factorial t : ℝ) ≤ Real.exp (t : ℝ) :=
    Real.pow_div_factorial_le_exp (t : ℝ) (Nat.cast_nonneg t) t
  have h2 : Real.exp (t : ℝ) = (Real.exp 1) ^ t := by
    rw [← Real.exp_nat_mul, mul_one]
  exact h2 ▸ h1

/-- Elementary binomial upper bound: `C(s, t) ≤ (e * s / t)^t` for `t ≥ 1`. -/
lemma choose_le_exp_pow {s t : ℕ} (ht : 1 ≤ t) :
    (Nat.choose s t : ℝ) ≤ (Real.exp 1 * (s : ℝ) / (t : ℝ)) ^ t := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < (Nat.factorial t : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
  have h1 : (Nat.choose s t : ℝ) * (Nat.factorial t : ℝ) ≤ (s : ℝ) ^ t := by
    have hnat : Nat.choose s t * Nat.factorial t ≤ s ^ t := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow s t
    exact_mod_cast hnat
  have h2 : (Nat.choose s t : ℝ) ≤ (s : ℝ) ^ t / (Nat.factorial t : ℝ) :=
    (le_div_iff₀ hfac_pos).mpr h1
  have h3 := pow_div_factorial_le_exp_pow t
  calc (Nat.choose s t : ℝ)
      ≤ (s : ℝ) ^ t / (Nat.factorial t : ℝ) := h2
    _ = ((s : ℝ) / (t : ℝ)) ^ t * ((t : ℝ) ^ t / (Nat.factorial t : ℝ)) := by
        rw [div_pow]
        field_simp [ht_pos.ne', hfac_pos.ne']
    _ ≤ ((s : ℝ) / (t : ℝ)) ^ t * (Real.exp 1) ^ t := by
        gcongr
    _ = (Real.exp 1 * (s : ℝ) / (t : ℝ)) ^ t := by
        rw [← mul_pow]
        congr 1
        ring

/-- Elementary upper bound: `C(a, b) * b! ≤ a^b`. -/
lemma choose_mul_factorial_le_pow (a b : ℕ) :
    (Nat.choose a b : ℝ) * (Nat.factorial b : ℝ) ≤ (a : ℝ) ^ b := by
  have hnat : Nat.choose a b * Nat.factorial b ≤ a ^ b := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow a b
  exact_mod_cast hnat

/-- Elementary lower bound on falling factorial: if `2 * (h + k) ≤ m`, then
`(m / 2)^k ≤ (m - h).descFactorial k`. -/
lemma half_pow_le_descFactorial {m h k : ℕ} (hmk : 2 * (h + k) ≤ m) :
    ((m : ℝ) / 2) ^ k ≤ ((m - h).descFactorial k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmk' : 2 * (h + k) ≤ m := by omega
    have hstep : (m : ℝ) / 2 ≤ ((m - h - k : ℕ) : ℝ) := by
      have : m ≤ 2 * (m - h - k) := by omega
      have hcast : (m : ℝ) ≤ 2 * ((m - h - k : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
    calc ((m : ℝ) / 2) ^ k * ((m : ℝ) / 2)
        ≤ ((m - h).descFactorial k : ℝ) * ((m - h - k : ℕ) : ℝ) := by
          gcongr
          exact ih hmk'
      _ = ((m - h - k : ℕ) : ℝ) * ((m - h).descFactorial k : ℝ) := mul_comm _ _

end BinomialHelpers

section DoubleCountingStep

open scoped Classical

/-- Core Alon–Sudakov extraction step: given a vertex subset `V` of size `m ≥ s ≥ 2t` (`t ≥ 2`)
in which every `s`-subset contains an independent set of size `t`, there exist an independent set
`X ⊆ V` of size `t / 2` and a disjoint subset `V' ⊆ V \ X` with no edges between `X` and `V'`
such that `|V'| ≥ (t^2 / (2 * e^2 * s^2)) * |V|`. -/
lemma step_indep_split {n s t : ℕ} {G : SimpleGraph (Fin n)} {V : Finset (Fin n)}
    (ht : 2 ≤ t) (hts : 2 * t ≤ s) (hsV : s ≤ V.card)
    (hV : ∀ S ⊆ V, S.card = s → ∃ I ⊆ S, I.card = t ∧ G.IsIndepSet (I : Set (Fin n))) :
    ∃ X V' : Finset (Fin n),
      X ⊆ V ∧ V' ⊆ V ∧ Disjoint X V' ∧
      X.card = t / 2 ∧ G.IsIndepSet (X : Set (Fin n)) ∧
      (∀ x ∈ X, ∀ y ∈ V', ¬ G.Adj x y) ∧
      ((t : ℝ) ^ 2 / (2 * (Real.exp 1) ^ 2 * (s : ℝ) ^ 2)) * (V.card : ℝ) ≤ (V'.card : ℝ) := by
  set m := V.card
  set h := t / 2
  set h' := t - h
  have hh_pos : 1 ≤ h := by omega
  have hh'_pos : 1 ≤ h' := by omega
  have hsum : h + h' = t := by omega
  have ht_le_2h' : t ≤ 2 * h' := by omega
  have htm : t ≤ m := by omega
  -- Family of independent sets of size `t` inside `V`.
  set It : Finset (Finset (Fin n)) :=
    (V.powersetCard t).filter (fun I => G.IsIndepSet (I : Set (Fin n)))
  -- Step 1: Double counting pairs `(I, S)` with `I ⊆ S ⊆ V`, `|I| = t`, `|S| = s`.
  have hcount1 : Nat.choose m s ≤ It.card * Nat.choose (m - t) (s - t) := by
    have hcover : V.powersetCard s ⊆
        It.biUnion (fun I => (V.powersetCard s).filter (fun S => I ⊆ S)) := by
      intro S hS
      rw [mem_powersetCard] at hS
      obtain ⟨I, hIS, hIc, hIind⟩ := hV S hS.1 hS.2
      rw [mem_biUnion]
      refine ⟨I, ?_, ?_⟩
      · rw [mem_filter, mem_powersetCard]
        exact ⟨⟨hIS.trans hS.1, hIc⟩, hIind⟩
      · rw [mem_filter, mem_powersetCard]
        exact ⟨hS, hIS⟩
    have hfiber : ∀ I ∈ It,
        ((V.powersetCard s).filter (fun S => I ⊆ S)).card ≤ Nat.choose (m - t) (s - t) := by
      intro I hI
      rw [mem_filter, mem_powersetCard] at hI
      have hcard_sdiff : (V \ I).card = m - t := by
        rw [Finset.card_sdiff_of_subset hI.1.1, hI.1.2]
      rw [← hcard_sdiff, ← Finset.card_powersetCard]
      apply Finset.card_le_card_of_injOn (fun S => S \ I)
      · intro S hS
        rw [mem_coe, mem_filter, mem_powersetCard] at hS
        rw [mem_coe, mem_powersetCard]
        refine ⟨Finset.sdiff_subset_sdiff hS.1.1 Subset.rfl, ?_⟩
        rw [Finset.card_sdiff_of_subset hS.2, hS.1.2, hI.1.2]
      · intro S₁ hS₁ S₂ hS₂ heq
        rw [mem_coe, mem_filter] at hS₁ hS₂
        have := congrArg (I ∪ ·) heq
        simpa [Finset.union_sdiff_of_subset hS₁.2, Finset.union_sdiff_of_subset hS₂.2] using this
    calc Nat.choose m s
        = (V.powersetCard s).card := (Finset.card_powersetCard s V).symm
      _ ≤ (It.biUnion (fun I => (V.powersetCard s).filter (fun S => I ⊆ S))).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ I ∈ It, ((V.powersetCard s).filter (fun S => I ⊆ S)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _I ∈ It, Nat.choose (m - t) (s - t) := Finset.sum_le_sum hfiber
      _ = It.card * Nat.choose (m - t) (s - t) := by simp
  -- Step 2: Double counting pairs `(X, I)` with `X ⊆ I ∈ It`, `|X| = h`.
  let F : Finset (Fin n) → Finset (Finset (Fin n)) :=
    fun X => (It.filter (fun I => X ⊆ I)).image (fun I => I \ X)
  have hF_card : ∀ X : Finset (Fin n), (F X).card = (It.filter (fun I => X ⊆ I)).card := by
    intro X
    apply Finset.card_image_of_injOn
    intro I₁ hI₁ I₂ hI₂ heq
    rw [mem_coe, mem_filter] at hI₁ hI₂
    have := congrArg (X ∪ ·) heq
    simpa [Finset.union_sdiff_of_subset hI₁.2, Finset.union_sdiff_of_subset hI₂.2] using this
  have hsum_F : ∑ X ∈ V.powersetCard h, (F X).card = It.card * Nat.choose t h := by
    simp_rw [hF_card]
    have hswap : ∑ X ∈ V.powersetCard h, (It.filter (fun I => X ⊆ I)).card =
        ∑ I ∈ It, ((V.powersetCard h).filter (fun X => X ⊆ I)).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    rw [hswap]
    have hinner : ∀ I ∈ It, ((V.powersetCard h).filter (fun X => X ⊆ I)).card = Nat.choose t h := by
      intro I hI
      rw [mem_filter, mem_powersetCard] at hI
      have heq : (V.powersetCard h).filter (fun X => X ⊆ I) = I.powersetCard h := by
        ext X
        simp only [mem_filter, mem_powersetCard]
        exact ⟨fun ⟨⟨_, hXc⟩, hXI⟩ => ⟨hXI, hXc⟩, fun ⟨hXI, hXc⟩ => ⟨⟨hXI.trans hI.1.1, hXc⟩, hXI⟩⟩
      rw [heq, Finset.card_powersetCard, hI.1.2]
    rw [Finset.sum_congr rfl hinner]
    simp
  -- Pigeonhole: pick `X ∈ V.powersetCard h` maximizing `(F X).card`.
  have hVph_ne : (V.powersetCard h).Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard]
    exact Nat.choose_pos (by omega)
  obtain ⟨X, hXmem, hXmax⟩ := Finset.exists_max_image (V.powersetCard h) (fun X => (F X).card) hVph_ne
  have hcount2 : It.card * Nat.choose t h ≤ (F X).card * Nat.choose m h := by
    calc It.card * Nat.choose t h
        = ∑ Y ∈ V.powersetCard h, (F Y).card := hsum_F.symm
      _ ≤ ∑ _Y ∈ V.powersetCard h, (F X).card := Finset.sum_le_sum (fun Y hY => hXmax Y hY)
      _ = (V.powersetCard h).card * (F X).card := by simp
      _ = (F X).card * Nat.choose m h := by rw [Finset.card_powersetCard, mul_comm]
  -- Step 3: Exact binomial cancellations in `ℕ`.
  have hbin_main : Nat.choose (m - h) h' ≤ (F X).card * Nat.choose s t := by
    have hmul1 : Nat.choose m s * Nat.choose s t = Nat.choose m t * Nat.choose (m - t) (s - t) :=
      Nat.choose_mul (n := m) (by omega : t ≤ s)
    have hmul2 : Nat.choose m t * Nat.choose t h = Nat.choose m h * Nat.choose (m - h) h' := by
      have := Nat.choose_mul (n := m) (by omega : h ≤ t)
      simpa [h'] using this
    have hpos1 : 0 < Nat.choose (m - t) (s - t) := Nat.choose_pos (by omega)
    have hpos2 : 0 < Nat.choose m h := Nat.choose_pos (by omega)
    have hstep1 : Nat.choose m t * Nat.choose (m - t) (s - t) ≤
        It.card * Nat.choose s t * Nat.choose (m - t) (s - t) := by
      calc Nat.choose m t * Nat.choose (m - t) (s - t)
          = Nat.choose m s * Nat.choose s t := hmul1.symm
        _ ≤ (It.card * Nat.choose (m - t) (s - t)) * Nat.choose s t :=
            Nat.mul_le_mul_right _ hcount1
        _ = It.card * Nat.choose s t * Nat.choose (m - t) (s - t) := by ring
    have hstep2 : Nat.choose m t ≤ It.card * Nat.choose s t :=
      Nat.le_of_mul_le_mul_right hstep1 hpos1
    have hstep3 : Nat.choose m h * Nat.choose (m - h) h' ≤
        Nat.choose m h * ((F X).card * Nat.choose s t) := by
      calc Nat.choose m h * Nat.choose (m - h) h'
          = Nat.choose m t * Nat.choose t h := hmul2.symm
        _ ≤ (It.card * Nat.choose s t) * Nat.choose t h :=
            Nat.mul_le_mul_right _ hstep2
        _ = (It.card * Nat.choose t h) * Nat.choose s t := by ring
        _ ≤ ((F X).card * Nat.choose m h) * Nat.choose s t :=
            Nat.mul_le_mul_right _ hcount2
        _ = Nat.choose m h * ((F X).card * Nat.choose s t) := by ring
    exact Nat.le_of_mul_le_mul_left hstep3 hpos2
  -- Define `V'` as the union of all `Y ∈ F X`.
  set V' : Finset (Fin n) := (F X).biUnion id
  rw [mem_powersetCard] at hXmem
  have hFX_sub : F X ⊆ V'.powersetCard h' := by
    intro Y hY
    rw [mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro y hy
      rw [mem_biUnion]
      exact ⟨Y, hY, hy⟩
    · rw [mem_image] at hY
      obtain ⟨I, hI, rfl⟩ := hY
      rw [mem_filter, mem_filter, mem_powersetCard] at hI
      rw [Finset.card_sdiff_of_subset hI.2, hI.1.1.2, hXmem.2]
  have hFX_le : (F X).card ≤ Nat.choose V'.card h' := by
    calc (F X).card ≤ (V'.powersetCard h').card := Finset.card_le_card hFX_sub
      _ = Nat.choose V'.card h' := Finset.card_powersetCard h' V'
  have hbin_V' : Nat.choose (m - h) h' ≤ Nat.choose V'.card h' * Nat.choose s t :=
    hbin_main.trans (Nat.mul_le_mul_right _ hFX_le)
  -- Nonemptiness of `F X` implies `X` is independent.
  have hFX_ne : (F X).Nonempty := by
    rw [← Finset.card_pos]
    have hpos : 0 < Nat.choose (m - h) h' := Nat.choose_pos (by omega)
    by_contra hc
    have h0 : (F X).card = 0 := by omega
    rw [h0, zero_mul] at hbin_main
    omega
  have hXind : G.IsIndepSet (X : Set (Fin n)) := by
    obtain ⟨Y, hY⟩ := hFX_ne
    rw [mem_image] at hY
    obtain ⟨I, hI, _⟩ := hY
    rw [mem_filter, mem_filter] at hI
    intro u hu v hv huv
    exact hI.1.2 (hI.2 hu) (hI.2 hv) huv
  have hV'_sub : V' ⊆ V := by
    intro y hy
    rw [mem_biUnion] at hy
    obtain ⟨Y, hY, hyY⟩ := hy
    rw [mem_image] at hY
    obtain ⟨I, hI, rfl⟩ := hY
    rw [mem_filter, mem_filter, mem_powersetCard] at hI
    exact hI.1.1.1 (Finset.sdiff_subset hyY)
  have hdisj : Disjoint X V' := by
    rw [Finset.disjoint_left]
    intro x hx hxV'
    rw [mem_biUnion] at hxV'
    obtain ⟨Y, hY, hxY⟩ := hxV'
    rw [mem_image] at hY
    obtain ⟨I, _, rfl⟩ := hY
    exact (Finset.mem_sdiff.mp hxY).2 hx
  have hno_edges : ∀ x ∈ X, ∀ y ∈ V', ¬ G.Adj x y := by
    intro x hx y hy
    rw [mem_biUnion] at hy
    obtain ⟨Y, hY, hyY⟩ := hy
    rw [mem_image] at hY
    obtain ⟨I, hI, rfl⟩ := hY
    rw [mem_filter, mem_filter] at hI
    have hxI : x ∈ I := hI.2 hx
    have hyI : y ∈ I := (Finset.mem_sdiff.mp hyY).1
    have hne : x ≠ y := fun hxy => (Finset.mem_sdiff.mp hyY).2 (hxy ▸ hx)
    exact hI.1.2 hxI hyI hne
  -- Step 4: Convert `C(m - h, h') ≤ C(|V'|, h') * C(s, t)` into the linear bound on `|V'|`.
  have hV'_card_bound :
      ((t : ℝ) ^ 2 / (2 * (Real.exp 1) ^ 2 * (s : ℝ) ^ 2)) * (m : ℝ) ≤ (V'.card : ℝ) := by
    have hreal : (Nat.choose (m - h) h' : ℝ) * (Nat.factorial h' : ℝ) ≤
        ((Nat.choose V'.card h' : ℝ) * (Nat.factorial h' : ℝ)) * (Nat.choose s t : ℝ) := by
      have hcast : (Nat.choose (m - h) h' : ℝ) ≤
          (Nat.choose V'.card h' : ℝ) * (Nat.choose s t : ℝ) := by exact_mod_cast hbin_V'
      have hfac_nn : (0 : ℝ) ≤ (Nat.factorial h' : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hLHS : ((m : ℝ) / 2) ^ h' ≤ (Nat.choose (m - h) h' : ℝ) * (Nat.factorial h' : ℝ) := by
      have hdesc : (Nat.choose (m - h) h' : ℝ) * (Nat.factorial h' : ℝ) =
          ((m - h).descFactorial h' : ℝ) := by
        have : Nat.choose (m - h) h' * Nat.factorial h' = (m - h).descFactorial h' := by
          rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
        exact_mod_cast this
      rw [hdesc]
      exact half_pow_le_descFactorial (by omega)
    have hRHS1 : (Nat.choose V'.card h' : ℝ) * (Nat.factorial h' : ℝ) ≤ (V'.card : ℝ) ^ h' :=
      choose_mul_factorial_le_pow V'.card h'
    have hbase_ge1 : (1 : ℝ) ≤ Real.exp 1 * (s : ℝ) / (t : ℝ) := by
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
      have hst : (t : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : t ≤ s)
      have he : (1 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      rw [le_div_iff₀ ht_pos]
      nlinarith
    have hRHS2 : (Nat.choose s t : ℝ) ≤ ((Real.exp 1 * (s : ℝ) / (t : ℝ)) ^ 2) ^ h' := by
      calc (Nat.choose s t : ℝ)
          ≤ (Real.exp 1 * (s : ℝ) / (t : ℝ)) ^ t := choose_le_exp_pow (by omega)
        _ ≤ (Real.exp 1 * (s : ℝ) / (t : ℝ)) ^ (2 * h') :=
            pow_le_pow_right₀ hbase_ge1 ht_le_2h'
        _ = ((Real.exp 1 * (s : ℝ) / (t : ℝ)) ^ 2) ^ h' := by rw [pow_mul]
    have hpow_ineq : ((m : ℝ) / 2) ^ h' ≤
        ((V'.card : ℝ) * (Real.exp 1 * (s : ℝ) / (t : ℝ)) ^ 2) ^ h' := by
      rw [mul_pow]
      calc ((m : ℝ) / 2) ^ h'
          ≤ (Nat.choose (m - h) h' : ℝ) * (Nat.factorial h' : ℝ) := hLHS
        _ ≤ ((Nat.choose V'.card h' : ℝ) * (Nat.factorial h' : ℝ)) * (Nat.choose s t : ℝ) := hreal
        _ ≤ (V'.card : ℝ) ^ h' * ((Real.exp 1 * (s : ℝ) / (t : ℝ)) ^ 2) ^ h' := by
            gcongr
    have hlin : (m : ℝ) / 2 ≤ (V'.card : ℝ) * (Real.exp 1 * (s : ℝ) / (t : ℝ)) ^ 2 := by
      by_contra hlt
      push Not at hlt
      have hpow_lt : ((V'.card : ℝ) * (Real.exp 1 * (s : ℝ) / (t : ℝ)) ^ 2) ^ h' <
          ((m : ℝ) / 2) ^ h' :=
        pow_lt_pow_left₀ hlt (by positivity) (by omega)
      linarith
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have hdenom_pos : (0 : ℝ) < 2 * (Real.exp 1) ^ 2 * (s : ℝ) ^ 2 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hdenom_pos]
    have hlin2 : (m : ℝ) * (t : ℝ) ^ 2 ≤ (V'.card : ℝ) * (2 * (Real.exp 1) ^ 2 * (s : ℝ) ^ 2) := by
      have hsq : (Real.exp 1 * (s : ℝ) / (t : ℝ)) ^ 2 =
          ((Real.exp 1) ^ 2 * (s : ℝ) ^ 2) / (t : ℝ) ^ 2 := by ring
      rw [hsq] at hlin
      have hmul := mul_le_mul_of_nonneg_right hlin (show (0 : ℝ) ≤ 2 * (t : ℝ) ^ 2 by positivity)
      have hL : (m : ℝ) / 2 * (2 * (t : ℝ) ^ 2) = (m : ℝ) * (t : ℝ) ^ 2 := by ring
      have hR : (V'.card : ℝ) * (((Real.exp 1) ^ 2 * (s : ℝ) ^ 2) / (t : ℝ) ^ 2) *
          (2 * (t : ℝ) ^ 2) = (V'.card : ℝ) * (2 * (Real.exp 1) ^ 2 * (s : ℝ) ^ 2) := by
        field_simp [ht_pos.ne']
      linarith
    linarith
  exact ⟨X, V', hXmem.1, hV'_sub, hdisj, hXmem.2, hXind, hno_edges, hV'_card_bound⟩

/-- Inductive iteration of `step_indep_split`: if `V` has `(s, t)`-local independence (`t ≥ 2`,
`2t ≤ s`) and `|V| * (t^2 / (2 e^2 s^2))^k ≥ s`, then `V` contains an independent set of size
at least `(k + 1) * (t / 2)`. -/
lemma iter_indep_split {n s t : ℕ} {G : SimpleGraph (Fin n)}
    (ht : 2 ≤ t) (hts : 2 * t ≤ s) :
    ∀ k : ℕ, ∀ V : Finset (Fin n),
      (∀ S ⊆ V, S.card = s → ∃ I ⊆ S, I.card = t ∧ G.IsIndepSet (I : Set (Fin n))) →
      (s : ℝ) ≤ (V.card : ℝ) * ((t : ℝ) ^ 2 / (2 * (Real.exp 1) ^ 2 * (s : ℝ) ^ 2)) ^ k →
      ∃ I ⊆ V, (k + 1) * (t / 2) ≤ I.card ∧ G.IsIndepSet (I : Set (Fin n)) := by
  intro k
  induction k with
  | zero =>
    intro V hV hsV
    simp only [pow_zero, mul_one] at hsV
    have hsV_nat : s ≤ V.card := by exact_mod_cast hsV
    obtain ⟨S, hSV, hSc⟩ := Finset.exists_subset_card_eq hsV_nat
    obtain ⟨I, hIS, hIc, hIind⟩ := hV S hSV hSc
    refine ⟨I, hIS.trans hSV, ?_, hIind⟩
    omega
  | succ k ih =>
    intro V hV hbound
    set ρ : ℝ := (t : ℝ) ^ 2 / (2 * (Real.exp 1) ^ 2 * (s : ℝ) ^ 2)
    have hρ_pos : 0 < ρ := by
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    have hρ_le1 : ρ ≤ 1 := by
      have ht_le_s : (t : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : t ≤ s)
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
      have he : (1 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      have hden : (0 : ℝ) < 2 * (Real.exp 1) ^ 2 * (s : ℝ) ^ 2 := by positivity
      rw [div_le_one hden]
      have hts2 : (t : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 := by nlinarith
      have he2 : (1 : ℝ) ≤ (Real.exp 1) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (s : ℝ)]
    have hsV_real : (s : ℝ) ≤ (V.card : ℝ) := by
      have hpow_le1 : ρ ^ (k + 1) ≤ 1 := pow_le_one₀ hρ_pos.le hρ_le1
      calc (s : ℝ) ≤ (V.card : ℝ) * ρ ^ (k + 1) := hbound
        _ ≤ (V.card : ℝ) * 1 := by gcongr
        _ = (V.card : ℝ) := mul_one _
    have hsV_nat : s ≤ V.card := by exact_mod_cast hsV_real
    obtain ⟨X, V', hXV, hV'V, hdisj, hXc, hXind, hno_edges, hV'card⟩ :=
      step_indep_split ht hts hsV_nat hV
    have hV'_local : ∀ S ⊆ V', S.card = s →
        ∃ I ⊆ S, I.card = t ∧ G.IsIndepSet (I : Set (Fin n)) :=
      fun S hSV' hSc => hV S (hSV'.trans hV'V) hSc
    have hV'_bound : (s : ℝ) ≤ (V'.card : ℝ) * ρ ^ k := by
      calc (s : ℝ) ≤ (V.card : ℝ) * ρ ^ (k + 1) := hbound
        _ = (ρ * (V.card : ℝ)) * ρ ^ k := by rw [pow_succ']; ring
        _ ≤ (V'.card : ℝ) * ρ ^ k := by gcongr
    obtain ⟨J, hJV', hJc, hJind⟩ := ih V' hV'_local hV'_bound
    refine ⟨X ∪ J, Finset.union_subset hXV (hJV'.trans hV'V), ?_, ?_⟩
    · have hdisjXJ : Disjoint X J := Disjoint.mono_right hJV' hdisj
      rw [Finset.card_union_of_disjoint hdisjXJ, hXc]
      have hmul : (k + 1 + 1) * (t / 2) = (t / 2) + (k + 1) * (t / 2) := by ring
      omega
    · intro u hu v hv huv
      rw [Finset.mem_coe, Finset.mem_union] at hu hv
      rcases hu with huX | huJ <;> rcases hv with hvX | hvJ
      · exact hXind huX hvX huv
      · exact hno_edges u huX v (hJV' hvJ)
      · exact fun hadj => hno_edges v hvX u (hJV' huJ) (G.symm.symm _ _ hadj)
      · exact hJind huJ hvJ huv

/-- Alon–Sudakov Theorem 2.2 (explicit finite form): if `G` on `Fin n` satisfies
`HasLocalIndependence G s t` with `2 ≤ t`, `2 * t ≤ s`, and
`s ≤ n * (t^2 / (2 e^2 s^2))^k`, then `G` contains an independent set of size at least
`(k + 1) * (t / 2)`. -/
theorem alon_sudakov_lower_bound {n s t k : ℕ} {G : SimpleGraph (Fin n)}
    (ht : 2 ≤ t) (hts : 2 * t ≤ s)
    (hG : HasLocalIndependence G s t)
    (hbound : (s : ℝ) ≤ (n : ℝ) * ((t : ℝ) ^ 2 / (2 * (Real.exp 1) ^ 2 * (s : ℝ) ^ 2)) ^ k) :
    ∃ I : Finset (Fin n), (k + 1) * (t / 2) ≤ I.card ∧ G.IsIndepSet (I : Set (Fin n)) := by
  have hV : ∀ S ⊆ (Finset.univ : Finset (Fin n)), S.card = s →
      ∃ I ⊆ S, I.card = t ∧ G.IsIndepSet (I : Set (Fin n)) :=
    fun S _ hS => hG.exists_exact hS
  have hbound' : (s : ℝ) ≤ ((Finset.univ : Finset (Fin n)).card : ℝ) *
      ((t : ℝ) ^ 2 / (2 * (Real.exp 1) ^ 2 * (s : ℝ) ^ 2)) ^ k := by
    simpa using hbound
  obtain ⟨I, _, hIc, hIind⟩ := iter_indep_split ht hts k Finset.univ hV hbound'
  exact ⟨I, hIc, hIind⟩

end DoubleCountingStep

end Erdos804
