import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# JSP-000661 (Erdős Problem #804) — Finite Weighted Random Graph Engine `G(n, p)`

A completely elementary, `MeasureTheory`-free formalization of the Erdős–Rényi random graph
distribution `G(n, p)` as an exact probability weight `probWeight U p A = p^|A| * (1-p)^(|U|-|A|)`
over `U.powerset`, where `U` is a finite set of edge slots.

Includes:
- Total probability `= 1` (`sum_probWeight_powerset`)
- Factorization on disjoint edge sets (`sum_probWeight_disjoint_union`)
- Exact marginalization (`sum_probWeight_restrict`)
- Fixed edge-set containment (`sum_probWeight_contains`) and avoidance (`sum_probWeight_disjoint`)
- Independent hitting of pairwise-disjoint edge families (`sum_probWeight_hits_all`)
- Upper-tail union bound on edge counts (`sum_probWeight_card_ge`)
- Graph conversion `graphOfEdges` and edge-set `edgesIn S` with `|edgesIn S| = C(|S|, 2)`.
-/

namespace Erdos804

open Finset

section AbstractProductMeasure

variable {α : Type*} [DecidableEq α]

/-- Exact binomial product probability weight of a subset `A` inside an edge-slot universe `U`. -/
def probWeight (U : Finset α) (p : ℝ) (A : Finset α) : ℝ :=
  p ^ A.card * (1 - p) ^ (U.card - A.card)

omit [DecidableEq α] in
lemma probWeight_nonneg {U A : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ probWeight U p A := by
  unfold probWeight
  have h1 : 0 ≤ 1 - p := by linarith
  positivity

/-- The product weights over all subsets of `U` sum to `1`. -/
lemma sum_probWeight_powerset (U : Finset α) (p : ℝ) :
    ∑ A ∈ U.powerset, probWeight U p A = 1 := by
  induction U using Finset.induction_on with
  | empty => simp [probWeight]
  | @insert a U ha ih =>
    have hdisj : Disjoint U.powerset (U.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro A hA hAimg
      rw [mem_powerset] at hA
      rw [mem_image] at hAimg
      obtain ⟨B, _, rfl⟩ := hAimg
      exact ha (hA (mem_insert_self a B))
    have hpow : (insert a U).powerset = U.powerset ∪ U.powerset.image (insert a) := by
      ext A
      simp only [mem_powerset, mem_union, mem_image]
      constructor
      · intro hA
        by_cases haA : a ∈ A
        · right
          refine ⟨A.erase a, ?_, Finset.insert_erase haA⟩
          intro x hx
          have hne : x ≠ a := (Finset.mem_erase.mp hx).1
          have hx' := hA (Finset.mem_erase.mp hx).2
          exact (Finset.mem_insert.mp hx').resolve_left hne
        · left
          intro x hx
          have hx' := hA hx
          rcases Finset.mem_insert.mp hx' with rfl | hxU
          · exact absurd hx haA
          · exact hxU
      · rintro (hA | ⟨B, hB, rfl⟩)
        · exact hA.trans (Finset.subset_insert a U)
        · exact Finset.insert_subset_insert a hB
    rw [hpow, Finset.sum_union hdisj]
    have h1 : ∑ A ∈ U.powerset, probWeight (insert a U) p A =
        (1 - p) * ∑ A ∈ U.powerset, probWeight U p A := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A hA
      rw [mem_powerset] at hA
      have hle : A.card ≤ U.card := Finset.card_le_card hA
      unfold probWeight
      rw [Finset.card_insert_of_notMem ha, Nat.succ_sub hle, pow_succ]
      ring
    have hinj : Set.InjOn (insert a) (U.powerset : Set (Finset α)) := by
      intro B₁ hB₁ B₂ hB₂ heq
      rw [mem_coe, mem_powerset] at hB₁ hB₂
      have ha1 : a ∉ B₁ := fun h => ha (hB₁ h)
      have ha2 : a ∉ B₂ := fun h => ha (hB₂ h)
      have := congrArg (fun S => S.erase a) heq
      simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    have h2 : ∑ A ∈ U.powerset.image (insert a), probWeight (insert a U) p A =
        p * ∑ B ∈ U.powerset, probWeight U p B := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro B hB
      rw [mem_powerset] at hB
      have haB : a ∉ B := fun h => ha (hB h)
      unfold probWeight
      rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haB,
          Nat.succ_sub_succ_eq_sub, pow_succ]
      ring
    rw [h1, h2, ih]
    ring

/-- Multiplicativity of `probWeight` across a disjoint union of universes. -/
lemma probWeight_union {U₁ U₂ B C : Finset α} (hdisj : Disjoint U₁ U₂)
    (hB : B ⊆ U₁) (hC : C ⊆ U₂) (p : ℝ) :
    probWeight (U₁ ∪ U₂) p (B ∪ C) = probWeight U₁ p B * probWeight U₂ p C := by
  have hdisjBC : Disjoint B C := Disjoint.mono hB hC hdisj
  have hleB : B.card ≤ U₁.card := Finset.card_le_card hB
  have hleC : C.card ≤ U₂.card := Finset.card_le_card hC
  unfold probWeight
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hdisjBC]
  have hsub : U₁.card + U₂.card - (B.card + C.card) = (U₁.card - B.card) + (U₂.card - C.card) := by
    omega
  rw [hsub, pow_add, pow_add]
  ring

/-- Exact factorization of probability weights for events depending on disjoint edge sets. -/
lemma sum_probWeight_disjoint_union {U₁ U₂ : Finset α} (hdisj : Disjoint U₁ U₂) (p : ℝ)
    (P₁ P₂ : Finset α → Prop) [DecidablePred P₁] [DecidablePred P₂] :
    ∑ A ∈ (U₁ ∪ U₂).powerset.filter (fun A => P₁ (A ∩ U₁) ∧ P₂ (A ∩ U₂)),
        probWeight (U₁ ∪ U₂) p A =
      (∑ B ∈ U₁.powerset.filter P₁, probWeight U₁ p B) *
      (∑ C ∈ U₂.powerset.filter P₂, probWeight U₂ p C) := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  symm
  apply Finset.sum_nbij (fun bc => bc.1 ∪ bc.2)
  · intro ⟨B, C⟩ hbc
    rw [mem_product, mem_filter, mem_powerset, mem_filter, mem_powerset] at hbc
    rcases hbc with ⟨⟨hBU₁, hP₁⟩, ⟨hCU₂, hP₂⟩⟩
    rw [mem_filter, mem_powerset]
    have hdisjCU₁ : Disjoint C U₁ := Disjoint.mono_left hCU₂ hdisj.symm
    have hdisjBU₂ : Disjoint B U₂ := Disjoint.mono_left hBU₁ hdisj
    have hcap1 : (B ∪ C) ∩ U₁ = B := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hBU₁,
          Finset.disjoint_iff_inter_eq_empty.mp hdisjCU₁, Finset.union_empty]
    have hcap2 : (B ∪ C) ∩ U₂ = C := by
      rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdisjBU₂,
          Finset.empty_union, Finset.inter_eq_left.mpr hCU₂]
    dsimp only
    exact ⟨Finset.union_subset_union hBU₁ hCU₂, hcap1.symm ▸ hP₁, hcap2.symm ▸ hP₂⟩
  · intro ⟨B₁, C₁⟩ h1 ⟨B₂, C₂⟩ h2 heq
    rw [mem_coe, mem_product, mem_filter, mem_powerset, mem_filter, mem_powerset] at h1 h2
    have h1B : (B₁ ∪ C₁) ∩ U₁ = B₁ := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h1.1.1,
          Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left h1.2.1 hdisj.symm),
          Finset.union_empty]
    have h2B : (B₂ ∪ C₂) ∩ U₁ = B₂ := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h2.1.1,
          Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left h2.2.1 hdisj.symm),
          Finset.union_empty]
    have h1C : (B₁ ∪ C₁) ∩ U₂ = C₁ := by
      rw [Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left h1.1.1 hdisj),
          Finset.empty_union, Finset.inter_eq_left.mpr h1.2.1]
    have h2C : (B₂ ∪ C₂) ∩ U₂ = C₂ := by
      rw [Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left h2.1.1 hdisj),
          Finset.empty_union, Finset.inter_eq_left.mpr h2.2.1]
    ext
    · have := congrArg (· ∩ U₁) heq
      rw [h1B, h2B] at this
      simp [this]
    · have := congrArg (· ∩ U₂) heq
      rw [h1C, h2C] at this
      simp [this]
  · intro A hA
    rw [mem_coe, mem_filter, mem_powerset] at hA
    refine ⟨(A ∩ U₁, A ∩ U₂), ?_, ?_⟩
    · rw [mem_coe, mem_product, mem_filter, mem_powerset, mem_filter, mem_powerset]
      exact ⟨⟨Finset.inter_subset_right, hA.2.1⟩, ⟨Finset.inter_subset_right, hA.2.2⟩⟩
    · dsimp only
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hA.1]
  · intro ⟨B, C⟩ hbc
    rw [mem_product, mem_filter, mem_powerset, mem_filter, mem_powerset] at hbc
    exact (probWeight_union hdisj hbc.1.1 hbc.2.1 p).symm

/-- Exact marginalization: an event depending only on `A ∩ F` (`F ⊆ U`) has the same probability
weight inside `U` as inside `F`. -/
lemma sum_probWeight_restrict {U F : Finset α} (hFU : F ⊆ U) (p : ℝ)
    (P : Finset α → Prop) [DecidablePred P] :
    ∑ A ∈ U.powerset.filter (fun A => P (A ∩ F)), probWeight U p A =
      ∑ B ∈ F.powerset.filter P, probWeight F p B := by
  have hsplit : F ∪ (U \ F) = U := Finset.union_sdiff_of_subset hFU
  have hdisj : Disjoint F (U \ F) := Finset.disjoint_sdiff
  have h := sum_probWeight_disjoint_union hdisj p P (fun _ => True)
  simp only [and_true, Finset.filter_true, sum_probWeight_powerset, mul_one] at h
  simpa [hsplit] using h

/-- Probability weight that `A` contains a fixed subset `T ⊆ U` is `p ^ T.card`. -/
lemma sum_probWeight_contains {U T : Finset α} (hTU : T ⊆ U) (p : ℝ) :
    ∑ A ∈ U.powerset.filter (fun A => T ⊆ A), probWeight U p A = p ^ T.card := by
  have heq : U.powerset.filter (fun A => T ⊆ A) = U.powerset.filter (fun A => A ∩ T = T) := by
    ext A
    simp only [mem_filter, Finset.inter_eq_right]
  rw [heq, sum_probWeight_restrict hTU p (fun B => B = T)]
  have hsing : T.powerset.filter (fun B => B = T) = {T} := by
    ext B
    simp only [mem_filter, mem_powerset, mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ Subset.rfl, h⟩⟩
  rw [hsing, Finset.sum_singleton]
  simp [probWeight]

/-- Probability weight that `A` is disjoint from a fixed subset `F ⊆ U` is `(1 - p) ^ F.card`. -/
lemma sum_probWeight_disjoint {U F : Finset α} (hFU : F ⊆ U) (p : ℝ) :
    ∑ A ∈ U.powerset.filter (fun A => Disjoint A F), probWeight U p A = (1 - p) ^ F.card := by
  have heq : U.powerset.filter (fun A => Disjoint A F) =
      U.powerset.filter (fun A => A ∩ F = ∅) := by
    ext A
    simp only [mem_filter, Finset.disjoint_iff_inter_eq_empty]
  rw [heq, sum_probWeight_restrict hFU p (fun B => B = ∅)]
  have hsing : F.powerset.filter (fun B => B = ∅) = {∅} := by
    ext B
    simp only [mem_filter, mem_powerset, mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ Finset.empty_subset F, h⟩⟩
  rw [hsing, Finset.sum_singleton]
  simp [probWeight]

/-- Probability weight that `A` intersects a fixed subset `F ⊆ U` is `1 - (1 - p) ^ F.card`. -/
lemma sum_probWeight_nonempty_inter {U F : Finset α} (hFU : F ⊆ U) (p : ℝ) :
    ∑ A ∈ U.powerset.filter (fun A => (A ∩ F).Nonempty), probWeight U p A =
      1 - (1 - p) ^ F.card := by
  have hpart := Finset.sum_filter_add_sum_filter_not U.powerset
    (fun A => (A ∩ F).Nonempty) (probWeight U p)
  rw [sum_probWeight_powerset] at hpart
  have hcomp : U.powerset.filter (fun A => ¬ (A ∩ F).Nonempty) =
      U.powerset.filter (fun A => Disjoint A F) := by
    ext A
    simp only [mem_filter, Finset.not_nonempty_iff_eq_empty, Finset.disjoint_iff_inter_eq_empty]
  rw [hcomp, sum_probWeight_disjoint hFU p] at hpart
  linarith

/-- Probability weight that `A` hits every member of a pairwise-disjoint family `ℱ` of subsets of
`U` equals `∏ S ∈ ℱ, (1 - (1 - p) ^ S.card)`. -/
lemma sum_probWeight_hits_all {U : Finset α} (p : ℝ)
    (ℱ : Finset (Finset α)) (hsub : ∀ S ∈ ℱ, S ⊆ U)
    (hpd : (ℱ : Set (Finset α)).PairwiseDisjoint id) :
    ∑ A ∈ U.powerset.filter (fun A => ∀ S ∈ ℱ, (A ∩ S).Nonempty), probWeight U p A =
      ∏ S ∈ ℱ, (1 - (1 - p) ^ S.card) := by
  have hbi : ℱ.biUnion id ⊆ U := by
    intro x hx
    rw [mem_biUnion] at hx
    obtain ⟨S, hS, hxS⟩ := hx
    exact hsub S hS hxS
  have hrestr : U.powerset.filter (fun A => ∀ S ∈ ℱ, (A ∩ S).Nonempty) =
      U.powerset.filter (fun A => ∀ S ∈ ℱ, ((A ∩ ℱ.biUnion id) ∩ S).Nonempty) := by
    ext A
    simp only [mem_filter]
    constructor <;> intro ⟨hA, h⟩ <;> refine ⟨hA, fun S hS => ?_⟩
    · have hSbi : S ⊆ ℱ.biUnion id := fun x hx => mem_biUnion.mpr ⟨S, hS, hx⟩
      rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hSbi]
      exact h S hS
    · have hSbi : S ⊆ ℱ.biUnion id := fun x hx => mem_biUnion.mpr ⟨S, hS, hx⟩
      have := h S hS
      rwa [Finset.inter_assoc, Finset.inter_eq_right.mpr hSbi] at this
  rw [hrestr, sum_probWeight_restrict hbi p (fun B => ∀ S ∈ ℱ, (B ∩ S).Nonempty)]
  clear hrestr hbi hsub U
  induction ℱ using Finset.induction_on with
  | empty =>
    simp [probWeight]
  | @insert S₀ ℱ hS₀ ih =>
    rw [Finset.prod_insert hS₀]
    have hpd' : (ℱ : Set (Finset α)).PairwiseDisjoint id :=
      hpd.subset (Finset.coe_subset.mpr (Finset.subset_insert S₀ ℱ))
    have hdisj : Disjoint S₀ (ℱ.biUnion id) := by
      rw [Finset.disjoint_biUnion_right]
      intro S hS
      have hne : S₀ ≠ S := fun h => hS₀ (h ▸ hS)
      exact hpd (Finset.mem_insert_self S₀ ℱ) (Finset.mem_insert_of_mem hS) hne
    have hbi_eq : (insert S₀ ℱ).biUnion id = S₀ ∪ ℱ.biUnion id := by
      simp [Finset.biUnion_insert]
    rw [hbi_eq]
    have hfilt : (S₀ ∪ ℱ.biUnion id).powerset.filter
          (fun B => ∀ S ∈ insert S₀ ℱ, (B ∩ S).Nonempty) =
        (S₀ ∪ ℱ.biUnion id).powerset.filter
          (fun B => (B ∩ S₀).Nonempty ∧ ∀ S ∈ ℱ, ((B ∩ ℱ.biUnion id) ∩ S).Nonempty) := by
      ext B
      simp only [mem_filter, Finset.mem_insert, forall_eq_or_imp]
      constructor <;> intro ⟨hB, h1, h2⟩ <;> refine ⟨hB, h1, fun S hS => ?_⟩
      · have hSbi : S ⊆ ℱ.biUnion id := fun x hx => mem_biUnion.mpr ⟨S, hS, hx⟩
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hSbi]
        exact h2 S hS
      · have hSbi : S ⊆ ℱ.biUnion id := fun x hx => mem_biUnion.mpr ⟨S, hS, hx⟩
        have := h2 S hS
        rwa [Finset.inter_assoc, Finset.inter_eq_right.mpr hSbi] at this
    rw [hfilt, sum_probWeight_disjoint_union hdisj p
      (fun B => B.Nonempty) (fun C => ∀ S ∈ ℱ, (C ∩ S).Nonempty)]
    rw [ih hpd']
    congr 1
    have h1 := sum_probWeight_nonempty_inter (Subset.rfl : S₀ ⊆ S₀) p
    have hEq : S₀.powerset.filter (fun B => (B ∩ S₀).Nonempty) =
        S₀.powerset.filter (fun B => B.Nonempty) := by
      ext B
      simp only [mem_filter, mem_powerset]
      constructor <;> intro ⟨hB, hne⟩ <;> refine ⟨hB, ?_⟩
      · rwa [Finset.inter_eq_left.mpr hB] at hne
      · rwa [Finset.inter_eq_left.mpr hB]
    rwa [hEq] at h1

/-- Elementary union bound for a finite union of finsets under a nonnegative function. -/
lemma sum_union_le_of_nonneg {S₁ S₂ : Finset α} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ S₁ ∪ S₂, f x ≤ (∑ x ∈ S₁, f x) + ∑ x ∈ S₂, f x := by
  have h := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := f)
  have hinter : 0 ≤ ∑ x ∈ S₁ ∩ S₂, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

/-- Elementary union bound for `biUnion` under a nonnegative function. -/
lemma sum_biUnion_le_of_nonneg {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (g : ι → Finset α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ I.biUnion g, f x ≤ ∑ i ∈ I, ∑ x ∈ g i, f x := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg hf).trans (add_le_add le_rfl ih)

/-- Union bound on an indexed family of predicates over `U.powerset`. -/
lemma sum_probWeight_exists_le {ι : Type*} [DecidableEq ι] (I : Finset ι) (U : Finset α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P : ι → Finset α → Prop) [∀ i, DecidablePred (P i)] :
    ∑ A ∈ U.powerset.filter (fun A => ∃ i ∈ I, P i A), probWeight U p A ≤
      ∑ i ∈ I, ∑ A ∈ U.powerset.filter (P i), probWeight U p A := by
  have hsub : U.powerset.filter (fun A => ∃ i ∈ I, P i A) ⊆
      I.biUnion (fun i => U.powerset.filter (P i)) := by
    intro A hA
    rw [mem_filter] at hA
    obtain ⟨i, hi, hPi⟩ := hA.2
    rw [mem_biUnion]
    exact ⟨i, hi, mem_filter.mpr ⟨hA.1, hPi⟩⟩
  calc ∑ A ∈ U.powerset.filter (fun A => ∃ i ∈ I, P i A), probWeight U p A
      ≤ ∑ A ∈ I.biUnion (fun i => U.powerset.filter (P i)), probWeight U p A :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun A _ _ => probWeight_nonneg hp0 hp1)
    _ ≤ ∑ i ∈ I, ∑ A ∈ U.powerset.filter (P i), probWeight U p A :=
        sum_biUnion_le_of_nonneg I (fun i => U.powerset.filter (P i))
          (fun A => probWeight_nonneg hp0 hp1)

/-- Edge-count upper tail: the probability weight that `|A ∩ F| ≥ L` is at most
`C(|F|, L) * p ^ L`. -/
lemma sum_probWeight_card_ge {U F : Finset α} (hFU : F ⊆ U) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (L : ℕ) :
    ∑ A ∈ U.powerset.filter (fun A => L ≤ (A ∩ F).card), probWeight U p A ≤
      (Nat.choose F.card L : ℝ) * p ^ L := by
  have hsub : U.powerset.filter (fun A => L ≤ (A ∩ F).card) ⊆
      U.powerset.filter (fun A => ∃ T ∈ F.powersetCard L, T ⊆ A) := by
    intro A hA
    rw [mem_filter] at hA ⊢
    refine ⟨hA.1, ?_⟩
    obtain ⟨T, hTAF, hTc⟩ := Finset.exists_subset_card_eq hA.2
    refine ⟨T, mem_powersetCard.mpr ⟨hTAF.trans Finset.inter_subset_right, hTc⟩,
      hTAF.trans Finset.inter_subset_left⟩
  calc ∑ A ∈ U.powerset.filter (fun A => L ≤ (A ∩ F).card), probWeight U p A
      ≤ ∑ A ∈ U.powerset.filter (fun A => ∃ T ∈ F.powersetCard L, T ⊆ A), probWeight U p A :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun A _ _ => probWeight_nonneg hp0 hp1)
    _ ≤ ∑ T ∈ F.powersetCard L, ∑ A ∈ U.powerset.filter (fun A => T ⊆ A), probWeight U p A :=
        sum_probWeight_exists_le (F.powersetCard L) U hp0 hp1 (fun T A => T ⊆ A)
    _ = ∑ T ∈ F.powersetCard L, p ^ L := by
        apply Finset.sum_congr rfl
        intro T hT
        rw [mem_powersetCard] at hT
        rw [sum_probWeight_contains (hT.1.trans hFU) p, hT.2]
    _ = (Nat.choose F.card L : ℝ) * p ^ L := by
        simp [Finset.card_powersetCard]

/-- Probabilistic existence lemma: if two bad events `B₁` and `B₂` have probability weights
summing to `< 1`, then there exists `A ∈ U.powerset` avoiding both `B₁` and `B₂`. -/
lemma exists_avoid_two_bad {U : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (B₁ B₂ : Finset α → Prop) [DecidablePred B₁] [DecidablePred B₂]
    (hsum : (∑ A ∈ U.powerset.filter B₁, probWeight U p A) +
            (∑ A ∈ U.powerset.filter B₂, probWeight U p A) < 1) :
    ∃ A ∈ U.powerset, ¬ B₁ A ∧ ¬ B₂ A := by
  by_contra hall
  push Not at hall
  have hcov : U.powerset ⊆ U.powerset.filter B₁ ∪ U.powerset.filter B₂ := by
    intro A hA
    rw [mem_union, mem_filter, mem_filter]
    by_cases h1 : B₁ A
    · exact Or.inl ⟨hA, h1⟩
    · exact Or.inr ⟨hA, hall A hA h1⟩
  have h1 : (1 : ℝ) ≤ (∑ A ∈ U.powerset.filter B₁, probWeight U p A) +
      (∑ A ∈ U.powerset.filter B₂, probWeight U p A) := by
    calc (1 : ℝ) = ∑ A ∈ U.powerset, probWeight U p A := (sum_probWeight_powerset U p).symm
      _ ≤ ∑ A ∈ U.powerset.filter B₁ ∪ U.powerset.filter B₂, probWeight U p A :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun A _ _ => probWeight_nonneg hp0 hp1)
      _ ≤ (∑ A ∈ U.powerset.filter B₁, probWeight U p A) +
          (∑ A ∈ U.powerset.filter B₂, probWeight U p A) :=
          sum_union_le_of_nonneg (fun A => probWeight_nonneg hp0 hp1)
  linarith

end AbstractProductMeasure

section FiniteGraphEdges

/-- All non-diagonal unordered pairs (`Sym2`) on `Fin n`, i.e., all potential edges of `K_n`. -/
def allEdges (n : ℕ) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter (fun e : Sym2 (Fin n) => ¬ e.IsDiag)

/-- Potential edges with both endpoints inside `S : Finset (Fin n)`. -/
def edgesIn {n : ℕ} (S : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  (allEdges n).filter (fun e => ∀ v ∈ e, v ∈ S)

lemma edgesIn_subset_allEdges {n : ℕ} (S : Finset (Fin n)) :
    edgesIn S ⊆ allEdges n :=
  Finset.filter_subset _ _

lemma mem_edgesIn_pair {n : ℕ} {S : Finset (Fin n)} {u v : Fin n} :
    s(u, v) ∈ edgesIn S ↔ u ≠ v ∧ u ∈ S ∧ v ∈ S := by
  simp only [edgesIn, allEdges, mem_filter, mem_univ, true_and, Sym2.mk_isDiag_iff]
  constructor
  · intro ⟨hne, hall⟩
    exact ⟨hne, hall u (Sym2.mem_mk_left u v), hall v (Sym2.mem_mk_right u v)⟩
  · rintro ⟨hne, hu, hv⟩
    refine ⟨hne, fun w hw => ?_⟩
    rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption

lemma edgesIn_mono {n : ℕ} {S T : Finset (Fin n)} (hST : S ⊆ T) :
    edgesIn S ⊆ edgesIn T := by
  intro e he
  rw [edgesIn, mem_filter] at he ⊢
  exact ⟨he.1, fun v hv => hST (he.2 v hv)⟩

/-- Exact edge count of `K_S`: `|(edgesIn S)| = C(|S|, 2)`. -/
lemma card_edgesIn {n : ℕ} (S : Finset (Fin n)) :
    (edgesIn S).card = Nat.choose S.card 2 := by
  rw [← Finset.card_powersetCard]
  apply Finset.card_bij (fun e _ => Finset.univ.filter (fun v => v ∈ e))
  · intro e he
    simp only [edgesIn, allEdges, mem_filter, mem_univ, true_and] at he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he.1
      rw [mem_powersetCard]
      have hset : Finset.univ.filter (fun w => w ∈ s(u, v)) = {u, v} := by
        ext w
        simp [Sym2.mem_iff]
      rw [hset]
      refine ⟨?_, Finset.card_pair huv⟩
      intro w hw
      rw [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact he.2 w (Sym2.mem_mk_left w v)
      · exact he.2 w (Sym2.mem_mk_right u w)
  · intro e₁ he₁ e₂ he₂ heq
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have hset1 : Finset.univ.filter (fun w => w ∈ s(u₁, v₁)) = {u₁, v₁} := by
          ext w; simp [Sym2.mem_iff]
        have hset2 : Finset.univ.filter (fun w => w ∈ s(u₂, v₂)) = {u₂, v₂} := by
          ext w; simp [Sym2.mem_iff]
        rw [hset1, hset2] at heq
        have hu1 : u₁ = u₂ ∨ u₁ = v₂ := by
          have : u₁ ∈ ({u₂, v₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self u₁ {v₁}
          simpa using this
        have hv1 : v₁ = u₂ ∨ v₁ = v₂ := by
          have : v₁ ∈ ({u₂, v₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
          simpa using this
        rw [edgesIn, allEdges, mem_filter, mem_filter] at he₁ he₂
        have hne1 : u₁ ≠ v₁ := by simpa [Sym2.mk_isDiag_iff] using he₁.1.2
        have hne2 : u₂ ≠ v₂ := by simpa [Sym2.mk_isDiag_iff] using he₂.1.2
        rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl
        · exact absurd rfl hne1
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hne1
  · intro P hP
    rw [mem_powersetCard] at hP
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hP.2
    refine ⟨s(u, v), ?_, ?_⟩
    · rw [mem_edgesIn_pair]
      exact ⟨huv, hP.1 (Finset.mem_insert_self u {v}),
        hP.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))⟩
    · ext w
      simp [Sym2.mem_iff]

/-- Convert a finite set of non-diagonal edges `A ⊆ allEdges n` into a `SimpleGraph (Fin n)`. -/
def graphOfEdges {n : ℕ} (A : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (A : Set (Sym2 (Fin n)))

lemma graphOfEdges_adj_iff {n : ℕ} {A : Finset (Sym2 (Fin n))} (hA : A ⊆ allEdges n)
    {u v : Fin n} :
    (graphOfEdges A).Adj u v ↔ s(u, v) ∈ A := by
  simp only [graphOfEdges, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  have hnd := (Finset.mem_filter.mp (hA h)).2
  simpa [Sym2.mk_isDiag_iff] using hnd

/-- Independence of `I` in `graphOfEdges A` is equivalent to `Disjoint A (edgesIn I)`. -/
lemma graphOfEdges_isIndepSet_iff {n : ℕ} {A : Finset (Sym2 (Fin n))} (hA : A ⊆ allEdges n)
    {I : Finset (Fin n)} :
    (graphOfEdges A).IsIndepSet (I : Set (Fin n)) ↔ Disjoint A (edgesIn I) := by
  constructor
  · intro hind
    rw [Finset.disjoint_left]
    intro e heA heI
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgesIn_pair] at heI
      exact hind heI.2.1 heI.2.2 heI.1 ((graphOfEdges_adj_iff hA).mpr heA)
  · intro hdisj u hu v hv huv hadj
    have heA : s(u, v) ∈ A := (graphOfEdges_adj_iff hA).mp hadj
    have heI : s(u, v) ∈ edgesIn I := mem_edgesIn_pair.mpr ⟨huv, hu, hv⟩
    exact Finset.disjoint_left.mp hdisj heA heI

end FiniteGraphEdges

end Erdos804
