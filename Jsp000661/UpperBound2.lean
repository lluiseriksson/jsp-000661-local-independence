import Jsp000661.Defs
import Jsp000661.LowerBound
import Jsp000661.RandomGraph
import Jsp000661.UpperBound1

/-!
# JSP-000661 (Erdős Problem #804) — Second Probabilistic Upper Bound (Alon–Sudakov Lemma 3.1 & Theorem 2.4)

We formalize Alon and Sudakov's greedy independent-set exposure argument (Lemma 3.1 & Theorem 2.4
Part 1) entirely in our finite weighted `G(n, p)` model with zero `MeasureTheory`:
1. `greedyIS A U`: a canonical maximal independent set of `A` inside `U`.
2. Exact local-dependence / Markov factorization (`greedyIS_eq_iff_inter_incEdges`): whether
   `greedyIS A U = I` depends strictly on edges incident to `I` (`incEdges U I`), independent of
   the residual edges `edgesIn (U \ I)`.
3. Pairwise-disjoint edge stars (`starEdge I v`) give the single-step failure bound
   `≤ (1 - (1 - p) ^ |I|) ^ (|U| - |I|)`.
4. Induction over `r` iterations yields `noIndepProb_le_pow`, and combining with
   `prob_exists_indep_card_ge` gives `exists_graph_greedy_regime` (yielding
   `f ⌊(log n)^3⌋₊ n ≤ C₃ * (log n)^2 / log (log n)` for all sufficiently large `n`).
-/

namespace Erdos804

open Real Finset

section GreedyIndependentSet

/-- Canonical greedy maximal independent set built by scanning a vertex list from tail to head. -/
def greedyISList {n : ℕ} (A : Finset (Sym2 (Fin n))) : List (Fin n) → Finset (Fin n)
  | [] => ∅
  | v :: vs =>
    let I := greedyISList A vs
    if ∀ u ∈ I, s(v, u) ∉ A then insert v I else I

/-- Canonical greedy maximal independent set of `A` on vertex set `U`. -/
def greedyIS {n : ℕ} (A : Finset (Sym2 (Fin n))) (U : Finset (Fin n)) : Finset (Fin n) :=
  greedyISList A (U.sort (· ≤ ·))

lemma greedyISList_subset {n : ℕ} (A : Finset (Sym2 (Fin n))) (L : List (Fin n)) :
    ∀ x ∈ greedyISList A L, x ∈ L := by
  induction L with
  | nil => simp [greedyISList]
  | cons v vs ih =>
    intro x hx
    simp only [greedyISList] at hx
    split_ifs at hx with h
    · rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem v (ih x hx')
    · exact List.mem_cons_of_mem v (ih x hx)

lemma greedyISList_nonempty {n : ℕ} (A : Finset (Sym2 (Fin n))) {L : List (Fin n)}
    (hL : L ≠ []) : (greedyISList A L).Nonempty := by
  induction L with
  | nil => exact absurd rfl hL
  | cons v vs ih =>
    simp only [greedyISList]
    split_ifs with h
    · exact Finset.insert_nonempty v _
    · push Not at h
      obtain ⟨u, hu, _⟩ := h
      exact ⟨u, hu⟩

lemma greedyISList_indep {n : ℕ} (A : Finset (Sym2 (Fin n))) (L : List (Fin n)) :
    Disjoint A (edgesIn (greedyISList A L)) := by
  induction L with
  | nil =>
    rw [greedyISList, Finset.disjoint_left]
    intro e _ he
    induction e using Sym2.ind with
    | _ u w => exact (Finset.notMem_empty u) (mem_edgesIn_pair.mp he).2.1
  | cons v vs ih =>
    simp only [greedyISList]
    split_ifs with h
    · rw [Finset.disjoint_left]
      intro e heA heI
      induction e using Sym2.ind with
      | _ u w =>
        rw [mem_edgesIn_pair] at heI
        rcases Finset.mem_insert.mp heI.2.1 with rfl | hu <;>
        rcases Finset.mem_insert.mp heI.2.2 with rfl | hw
        · exact heI.1 rfl
        · exact h w hw heA
        · exact h u hu (by rwa [Sym2.eq_swap])
        · exact Finset.disjoint_left.mp ih heA (mem_edgesIn_pair.mpr ⟨heI.1, hu, hw⟩)
    · exact ih

lemma greedyISList_dominating {n : ℕ} (A : Finset (Sym2 (Fin n))) (L : List (Fin n)) :
    ∀ v ∈ L, v ∉ greedyISList A L → ∃ u ∈ greedyISList A L, s(v, u) ∈ A := by
  induction L with
  | nil => simp
  | cons w ws ih =>
    intro v hv hnot
    simp only [greedyISList] at hnot ⊢
    rcases List.mem_cons.mp hv with rfl | hvws
    · split_ifs at hnot ⊢ with h
      · exact absurd (Finset.mem_insert_self v _) hnot
      · push Not at h
        exact h
    · split_ifs at hnot ⊢ with h
      · have hnot' : v ∉ greedyISList A ws := fun hv' => hnot (Finset.mem_insert_of_mem hv')
        obtain ⟨u, hu, he⟩ := ih v hvws hnot'
        exact ⟨u, Finset.mem_insert_of_mem hu, he⟩
      · exact ih v hvws hnot

lemma greedyIS_subset {n : ℕ} (A : Finset (Sym2 (Fin n))) (U : Finset (Fin n)) :
    greedyIS A U ⊆ U := by
  intro x hx
  have := greedyISList_subset A (U.sort (· ≤ ·)) x hx
  exact (Finset.mem_sort (· ≤ ·)).mp this

lemma greedyIS_nonempty {n : ℕ} (A : Finset (Sym2 (Fin n))) {U : Finset (Fin n)}
    (hU : U.Nonempty) : (greedyIS A U).Nonempty := by
  apply greedyISList_nonempty
  intro hnil
  obtain ⟨x, hx⟩ := hU
  have : x ∈ U.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hx
  rw [hnil] at this
  exact List.not_mem_nil this

lemma greedyIS_indep {n : ℕ} (A : Finset (Sym2 (Fin n))) (U : Finset (Fin n)) :
    Disjoint A (edgesIn (greedyIS A U)) :=
  greedyISList_indep A (U.sort (· ≤ ·))

lemma greedyIS_dominating {n : ℕ} (A : Finset (Sym2 (Fin n))) (U : Finset (Fin n))
    {v : Fin n} (hv : v ∈ U) (hvnot : v ∉ greedyIS A U) :
    ∃ u ∈ greedyIS A U, s(v, u) ∈ A :=
  greedyISList_dominating A (U.sort (· ≤ ·)) v ((Finset.mem_sort (· ≤ ·)).mpr hv) hvnot

/-- All potential edges inside `U` that have at least one endpoint in `I`. -/
def incEdges {n : ℕ} (U I : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  (edgesIn U).filter (fun e => ∃ u ∈ I, u ∈ e)

lemma incEdges_disjoint_edgesIn_sdiff {n : ℕ} (U I : Finset (Fin n)) :
    Disjoint (incEdges U I) (edgesIn (U \ I)) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  rw [incEdges, mem_filter] at he1
  obtain ⟨u, huI, hue⟩ := he1.2
  rw [edgesIn, mem_filter] at he2
  exact (Finset.mem_sdiff.mp (he2.2 u hue)).2 huI

lemma incEdges_union_edgesIn_sdiff {n : ℕ} (U I : Finset (Fin n)) :
    incEdges U I ∪ edgesIn (U \ I) = edgesIn U := by
  ext e
  simp only [mem_union, incEdges, mem_filter]
  constructor
  · rintro (⟨he, _⟩ | he)
    · exact he
    · exact edgesIn_mono Finset.sdiff_subset he
  · intro he
    by_cases h : ∃ u ∈ I, u ∈ e
    · exact Or.inl ⟨he, h⟩
    · right
      push Not at h
      rw [edgesIn, mem_filter] at he ⊢
      exact ⟨he.1, fun v hv => Finset.mem_sdiff.mpr ⟨he.2 v hv, fun hvI => h v hvI hv⟩⟩

/-- Key Markov / local-dependence lemma for `greedyISList`: if `greedyISList A L ⊆ I` and `A`, `B`
agree on all edges in `incEdges U I`, then `greedyISList B L = greedyISList A L`. -/
lemma greedyISList_eq_of_agree_incEdges {n : ℕ} {U I : Finset (Fin n)}
    {A B : Finset (Sym2 (Fin n))} (hagree : ∀ e ∈ incEdges U I, e ∈ A ↔ e ∈ B) :
    ∀ L : List (Fin n), L.Nodup → (∀ v ∈ L, v ∈ U) → greedyISList A L ⊆ I →
      greedyISList B L = greedyISList A L := by
  intro L
  induction L with
  | nil => intros; rfl
  | cons v vs ih =>
    intro hnodup hsubU hsubI
    have hnodup_vs : vs.Nodup := (List.nodup_cons.mp hnodup).2
    have hv_not_vs : v ∉ vs := (List.nodup_cons.mp hnodup).1
    have hsubU_vs : ∀ w ∈ vs, w ∈ U := fun w hw => hsubU w (List.mem_cons_of_mem v hw)
    have hprev_sub : greedyISList A vs ⊆ greedyISList A (v :: vs) := by
      simp only [greedyISList]
      split_ifs
      · exact Finset.subset_insert v _
      · exact Subset.rfl
    have hIH : greedyISList B vs = greedyISList A vs :=
      ih hnodup_vs hsubU_vs (hprev_sub.trans hsubI)
    simp only [greedyISList, hIH]
    have hiff : (∀ u ∈ greedyISList A vs, s(v, u) ∉ B) ↔ (∀ u ∈ greedyISList A vs, s(v, u) ∉ A) := by
      apply forall₂_congr
      intro u hu
      have hu_vs : u ∈ vs := greedyISList_subset A vs u hu
      have hne : v ≠ u := fun h => hv_not_vs (h ▸ hu_vs)
      have huI : u ∈ I := hsubI (hprev_sub hu)
      have he_inc : s(v, u) ∈ incEdges U I := by
        rw [incEdges, mem_filter]
        exact ⟨mem_edgesIn_pair.mpr ⟨hne, hsubU v List.mem_cons_self, hsubU_vs u hu_vs⟩,
          ⟨u, huI, Sym2.mem_mk_right v u⟩⟩
      exact (hagree (s(v, u)) he_inc).not.symm
    by_cases hcond : ∀ u ∈ greedyISList A vs, s(v, u) ∉ A
    · rw [if_pos (hiff.mpr hcond), if_pos hcond]
    · rw [if_neg (fun h => hcond (hiff.mp h)), if_neg hcond]

/-- Markov characterization: `greedyIS A U = I` iff `greedyIS (A ∩ incEdges U I) U = I`. -/
lemma greedyIS_eq_iff_inter_incEdges {n : ℕ} {U I : Finset (Fin n)}
    {A : Finset (Sym2 (Fin n))} :
    greedyIS A U = I ↔ greedyIS (A ∩ incEdges U I) U = I := by
  have hagree : ∀ e ∈ incEdges U I, e ∈ A ↔ e ∈ A ∩ incEdges U I := by
    intro e he
    simp [mem_inter, he]
  have hnodup : (U.sort (· ≤ ·)).Nodup := Finset.sort_nodup U (· ≤ ·)
  have hsubU : ∀ v ∈ U.sort (· ≤ ·), v ∈ U := fun v hv => (Finset.mem_sort (· ≤ ·)).mp hv
  constructor
  · intro h
    have heq := greedyISList_eq_of_agree_incEdges hagree (U.sort (· ≤ ·)) hnodup hsubU (h ▸ Subset.rfl)
    exact heq.trans h
  · intro h
    have hagree' : ∀ e ∈ incEdges U I, e ∈ A ∩ incEdges U I ↔ e ∈ A :=
      fun e he => (hagree e he).symm
    have hsubI : greedyISList (A ∩ incEdges U I) (U.sort (· ≤ ·)) ⊆ I := le_of_eq h
    have heq := greedyISList_eq_of_agree_incEdges hagree' (U.sort (· ≤ ·)) hnodup hsubU hsubI
    exact heq.trans h

/-- The edge star connecting a vertex `v ∈ U \ I` to every vertex in `I`. -/
def starEdge {n : ℕ} (I : Finset (Fin n)) (v : Fin n) : Finset (Sym2 (Fin n)) :=
  I.image (fun u => s(v, u))

lemma starEdge_subset_incEdges {n : ℕ} {U I : Finset (Fin n)} (hIU : I ⊆ U)
    {v : Fin n} (hv : v ∈ U \ I) :
    starEdge I v ⊆ incEdges U I := by
  intro e he
  rw [starEdge, mem_image] at he
  obtain ⟨u, huI, rfl⟩ := he
  have hne : v ≠ u := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ huI)
  rw [incEdges, mem_filter]
  exact ⟨mem_edgesIn_pair.mpr ⟨hne, (Finset.mem_sdiff.mp hv).1, hIU huI⟩,
    ⟨u, huI, Sym2.mem_mk_right v u⟩⟩

lemma card_starEdge {n : ℕ} {I : Finset (Fin n)} {v : Fin n} :
    (starEdge I v).card = I.card := by
  apply Finset.card_image_of_injOn
  intro u₁ _ u₂ _ heq
  rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

lemma starEdge_disjoint {n : ℕ} {I : Finset (Fin n)} {v₁ v₂ : Fin n}
    (_hv₁ : v₁ ∉ I) (hv₂ : v₂ ∉ I) (hne : v₁ ≠ v₂) :
    Disjoint (starEdge I v₁) (starEdge I v₂) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  rw [starEdge, mem_image] at h1 h2
  obtain ⟨u₁, hu₁, rfl⟩ := h1
  obtain ⟨u₂, hu₂, heq⟩ := h2
  rcases Sym2.eq_iff.mp heq with ⟨hv, _⟩ | ⟨hvu, _⟩
  · exact hne hv.symm
  · exact hv₂ (hvu ▸ hu₁)

/-- Single-step probability weight bound for `greedyIS B U = I` inside `incEdges U I`:
`≤ (1 - (1 - p) ^ |I|) ^ (|U| - |I|)`. -/
lemma prob_greedyIS_eq_le {n : ℕ} {U I : Finset (Fin n)} (hIU : I ⊆ U) (hIne : I.Nonempty)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ B ∈ (incEdges U I).powerset.filter (fun B => greedyIS B U = I),
      probWeight (incEdges U I) p B ≤
      (1 - (1 - p) ^ I.card) ^ (U.card - I.card) := by
  set ℱ : Finset (Finset (Sym2 (Fin n))) := (U \ I).image (starEdge I)
  have hsub : (incEdges U I).powerset.filter (fun B => greedyIS B U = I) ⊆
      (incEdges U I).powerset.filter (fun B => ∀ S ∈ ℱ, (B ∩ S).Nonempty) := by
    intro B hB
    rw [mem_filter] at hB ⊢
    refine ⟨hB.1, fun S hS => ?_⟩
    rw [mem_image] at hS
    obtain ⟨v, hv, rfl⟩ := hS
    have hvU : v ∈ U := (Finset.mem_sdiff.mp hv).1
    have hvnotI : v ∉ I := (Finset.mem_sdiff.mp hv).2
    have hdom := greedyIS_dominating B U hvU (hB.2.symm ▸ hvnotI)
    rw [hB.2] at hdom
    obtain ⟨u, huI, heB⟩ := hdom
    exact ⟨s(v, u), mem_inter.mpr ⟨heB, mem_image.mpr ⟨u, huI, rfl⟩⟩⟩
  have hℱ_sub : ∀ S ∈ ℱ, S ⊆ incEdges U I := by
    intro S hS
    rw [mem_image] at hS
    obtain ⟨v, hv, rfl⟩ := hS
    exact starEdge_subset_incEdges hIU hv
  have hℱ_pd : (ℱ : Set (Finset (Sym2 (Fin n)))).PairwiseDisjoint id := by
    intro S₁ hS₁ S₂ hS₂ hne
    dsimp only [Function.onFun, id_eq]
    rw [mem_coe, mem_image] at hS₁ hS₂
    obtain ⟨v₁, hv₁, rfl⟩ := hS₁
    obtain ⟨v₂, hv₂, rfl⟩ := hS₂
    have hvne : v₁ ≠ v₂ := fun h => hne (h ▸ rfl)
    exact starEdge_disjoint (Finset.mem_sdiff.mp hv₁).2 (Finset.mem_sdiff.mp hv₂).2 hvne
  have hcard_ℱ : ℱ.card = U.card - I.card := by
    rw [← Finset.card_sdiff_of_subset hIU]
    apply Finset.card_image_of_injOn
    intro v₁ hv₁ v₂ hv₂ heq
    by_contra hne
    have hdisj := starEdge_disjoint (Finset.mem_sdiff.mp hv₁).2 (Finset.mem_sdiff.mp hv₂).2 hne
    rw [heq] at hdisj
    have hne_star : (starEdge I v₂).Nonempty := hIne.image _
    obtain ⟨e, he⟩ := hne_star
    exact Finset.disjoint_left.mp hdisj he he
  calc ∑ B ∈ (incEdges U I).powerset.filter (fun B => greedyIS B U = I),
        probWeight (incEdges U I) p B
      ≤ ∑ B ∈ (incEdges U I).powerset.filter (fun B => ∀ S ∈ ℱ, (B ∩ S).Nonempty),
        probWeight (incEdges U I) p B :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun B _ _ => probWeight_nonneg hp0 hp1)
    _ = ∏ S ∈ ℱ, (1 - (1 - p) ^ S.card) := by
        convert sum_probWeight_hits_all p ℱ hℱ_sub hℱ_pd
    _ = ∏ _S ∈ ℱ, (1 - (1 - p) ^ I.card) := by
        apply Finset.prod_congr rfl
        intro S hS
        rw [mem_image] at hS
        obtain ⟨v, _, rfl⟩ := hS
        rw [card_starEdge]
    _ = (1 - (1 - p) ^ I.card) ^ (U.card - I.card) := by
        rw [Finset.prod_const, hcard_ℱ]

end GreedyIndependentSet

section GreedyExposureInduction

open scoped Classical

/-- Probability weight on `edgesIn U` that `A` has no independent subset of size `≥ t` in `U`. -/
noncomputable def noIndepProb {n : ℕ} (U : Finset (Fin n)) (t : ℕ) (p : ℝ) : ℝ :=
  ∑ A ∈ (edgesIn U).powerset.filter (fun A => ∀ I ⊆ U, t ≤ I.card → ¬ Disjoint A (edgesIn I)),
    probWeight (edgesIn U) p A

lemma noIndepProb_le_one {n : ℕ} (U : Finset (Fin n)) (t : ℕ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    noIndepProb U t p ≤ 1 := by
  unfold noIndepProb
  calc _ ≤ ∑ A ∈ (edgesIn U).powerset, probWeight (edgesIn U) p A :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun A _ _ => probWeight_nonneg hp0 hp1)
    _ = 1 := sum_probWeight_powerset (edgesIn U) p

/-- Elementary count of subsets of `U` of size `< t`: `≤ (|U| + 1) ^ t`. -/
lemma card_subsets_lt_le {α : Type*} [DecidableEq α] (U : Finset α) (t : ℕ) :
    ((U.powerset.filter (fun I => I.card < t)).card : ℝ) ≤ ((U.card : ℝ) + 1) ^ t := by
  have hnat : (U.powerset.filter (fun I => I.card < t)).card ≤ (U.card + 1) ^ t := by
    have hbi : U.powerset.filter (fun I => I.card < t) ⊆
        (Finset.range t).biUnion (fun j => U.powersetCard j) := by
      intro I hI
      rw [mem_filter, mem_powerset] at hI
      rw [mem_biUnion]
      exact ⟨I.card, mem_range.mpr hI.2, mem_powersetCard.mpr ⟨hI.1, rfl⟩⟩
    calc (U.powerset.filter (fun I => I.card < t)).card
        ≤ ((Finset.range t).biUnion (fun j => U.powersetCard j)).card :=
          Finset.card_le_card hbi
      _ ≤ ∑ j ∈ Finset.range t, (U.powersetCard j).card := Finset.card_biUnion_le
      _ = ∑ j ∈ Finset.range t, Nat.choose U.card j := by
          apply Finset.sum_congr rfl; intro j _; exact Finset.card_powersetCard j U
      _ ≤ ∑ j ∈ Finset.range t, U.card ^ j := by
          apply Finset.sum_le_sum
          intro j _
          calc Nat.choose U.card j ≤ Nat.choose U.card j * Nat.factorial j :=
                Nat.le_mul_of_pos_right _ (Nat.factorial_pos j)
            _ = U.card.descFactorial j := by rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
            _ ≤ U.card ^ j := Nat.descFactorial_le_pow U.card j
      _ ≤ (U.card + 1) ^ t := by
          clear hbi
          by_cases hU0 : U.card = 0
          · rw [hU0, zero_add, one_pow]
            cases t with
            | zero => simp
            | succ k =>
              rw [Finset.sum_range_succ']
              simp
          · have hU1 : 1 ≤ U.card := Nat.pos_of_ne_zero hU0
            induction t with
            | zero => simp
            | succ k ih =>
              rw [Finset.sum_range_succ, pow_succ]
              have h1 : U.card ^ k ≤ (U.card + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ _) k
              have h2 : 2 * (U.card + 1) ^ k ≤ (U.card + 1) ^ k * (U.card + 1) := by
                rw [mul_comm 2]
                exact Nat.mul_le_mul_left _ (by omega)
              omega
  exact_mod_cast hnat

/-- Alon–Sudakov Lemma 3.1 (exact finite iterative exposure): if `s₀ + r * t ≤ U.card`, `1 ≤ t`,
and `0 ≤ p ≤ 1`, then
`noIndepProb U t p ≤ ((|U| + 1)^t * (1 - (1 - p)^t)^s₀)^r`. -/
lemma noIndepProb_le_pow {n : ℕ} (s₀ t : ℕ) {p : ℝ} (ht : 1 ≤ t) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ r : ℕ, ∀ U : Finset (Fin n), s₀ + r * t ≤ U.card →
      noIndepProb U t p ≤ (((U.card : ℝ) + 1) ^ t * (1 - (1 - p) ^ t) ^ s₀) ^ r := by
  intro r
  induction r with
  | zero =>
    intro U _
    simpa using noIndepProb_le_one U t hp0 hp1
  | succ r ih =>
    intro U hUcard
    have hUne : U.Nonempty := by
      rw [← Finset.card_pos]
      have : 1 ≤ (r + 1) * t := by nlinarith
      omega
    set ℐ := U.powerset.filter (fun I => I.card < t ∧ I.Nonempty)
    have hcover : (edgesIn U).powerset.filter
          (fun A => ∀ I ⊆ U, t ≤ I.card → ¬ Disjoint A (edgesIn I)) ⊆
        (edgesIn U).powerset.filter
          (fun A => ∃ I ∈ ℐ,
            greedyIS (A ∩ incEdges U I) U = I ∧
            (∀ J ⊆ U \ I, t ≤ J.card → ¬ Disjoint (A ∩ edgesIn (U \ I)) (edgesIn J))) := by
      intro A hA
      rw [mem_filter] at hA ⊢
      refine ⟨hA.1, greedyIS A U, ?_, ?_, ?_⟩
      · rw [mem_filter, mem_powerset]
        refine ⟨greedyIS_subset A U, ?_, greedyIS_nonempty A hUne⟩
        by_contra hge
        push Not at hge
        exact hA.2 (greedyIS A U) (greedyIS_subset A U) hge (greedyIS_indep A U)
      · exact greedyIS_eq_iff_inter_incEdges.mp rfl
      · intro J hJ htJ hdisj
        have hdisj' : Disjoint A (edgesIn J) := by
          rw [Finset.disjoint_left] at hdisj ⊢
          intro e heA heJ
          have heU : e ∈ edgesIn (U \ greedyIS A U) := edgesIn_mono hJ heJ
          exact hdisj (mem_inter.mpr ⟨heA, heU⟩) heJ
        exact hA.2 J (hJ.trans Finset.sdiff_subset) htJ hdisj'
    have h1 : noIndepProb U t p ≤
        ∑ I ∈ ℐ, ∑ A ∈ (edgesIn U).powerset.filter
          (fun A => greedyIS (A ∩ incEdges U I) U = I ∧
            (∀ J ⊆ U \ I, t ≤ J.card → ¬ Disjoint (A ∩ edgesIn (U \ I)) (edgesIn J))),
          probWeight (edgesIn U) p A := by
      unfold noIndepProb
      calc _ ≤ ∑ A ∈ (edgesIn U).powerset.filter
                (fun A => ∃ I ∈ ℐ,
                  greedyIS (A ∩ incEdges U I) U = I ∧
                  (∀ J ⊆ U \ I, t ≤ J.card → ¬ Disjoint (A ∩ edgesIn (U \ I)) (edgesIn J))),
                probWeight (edgesIn U) p A :=
              Finset.sum_le_sum_of_subset_of_nonneg hcover
                (fun A _ _ => probWeight_nonneg hp0 hp1)
        _ ≤ _ := sum_probWeight_exists_le ℐ (edgesIn U) hp0 hp1 _
    have hterm : ∀ I ∈ ℐ,
        ∑ A ∈ (edgesIn U).powerset.filter
          (fun A => greedyIS (A ∩ incEdges U I) U = I ∧
            (∀ J ⊆ U \ I, t ≤ J.card → ¬ Disjoint (A ∩ edgesIn (U \ I)) (edgesIn J))),
          probWeight (edgesIn U) p A ≤
        (1 - (1 - p) ^ t) ^ s₀ * (((U.card : ℝ) + 1) ^ t * (1 - (1 - p) ^ t) ^ s₀) ^ r := by
      intro I hI
      rw [mem_filter, mem_powerset] at hI
      rcases hI with ⟨hIU, hIlt, hIne⟩
      have hfac := sum_probWeight_disjoint_union (incEdges_disjoint_edgesIn_sdiff U I) p
        (fun B => greedyIS B U = I)
        (fun C => ∀ J ⊆ U \ I, t ≤ J.card → ¬ Disjoint C (edgesIn J))
      rw [incEdges_union_edgesIn_sdiff U I] at hfac
      rw [hfac]
      have hleft : ∑ B ∈ (incEdges U I).powerset.filter (fun B => greedyIS B U = I),
          probWeight (incEdges U I) p B ≤ (1 - (1 - p) ^ t) ^ s₀ := by
        have hstep := prob_greedyIS_eq_le hIU hIne hp0 hp1
        have h1mp_nn : 0 ≤ 1 - p := by linarith
        have h1mp_le1 : 1 - p ≤ 1 := by linarith
        have hpow_mono : (1 - p) ^ t ≤ (1 - p) ^ I.card :=
          pow_le_pow_of_le_one h1mp_nn h1mp_le1 hIlt.le
        have hbase_le : 1 - (1 - p) ^ I.card ≤ 1 - (1 - p) ^ t := by linarith
        have hbase_nn : 0 ≤ 1 - (1 - p) ^ I.card := by
          have : (1 - p) ^ I.card ≤ 1 := pow_le_one₀ h1mp_nn h1mp_le1
          linarith
        have hbase_t_le1 : 1 - (1 - p) ^ t ≤ 1 := by
          have : 0 ≤ (1 - p) ^ t := pow_nonneg h1mp_nn t
          linarith
        have hbase_t_nn : 0 ≤ 1 - (1 - p) ^ t := le_trans hbase_nn hbase_le
        have hexp_ge : s₀ ≤ U.card - I.card := by
          have : (r + 1) * t = r * t + t := by ring
          omega
        calc _ ≤ (1 - (1 - p) ^ I.card) ^ (U.card - I.card) := hstep
          _ ≤ (1 - (1 - p) ^ t) ^ (U.card - I.card) :=
              pow_le_pow_left₀ hbase_nn hbase_le _
          _ ≤ (1 - (1 - p) ^ t) ^ s₀ :=
              pow_le_pow_of_le_one hbase_t_nn hbase_t_le1 hexp_ge
      have hright_card : s₀ + r * t ≤ (U \ I).card := by
        rw [Finset.card_sdiff_of_subset hIU]
        have : (r + 1) * t = r * t + t := by ring
        omega
      have hright : noIndepProb (U \ I) t p ≤
          (((U.card : ℝ) + 1) ^ t * (1 - (1 - p) ^ t) ^ s₀) ^ r := by
        have hIH := ih (U \ I) hright_card
        have hsub_card : ((U \ I).card : ℝ) ≤ (U.card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.sdiff_subset (s := U) (t := I))
        have h1mp_nn : 0 ≤ 1 - p := by linarith
        have h1mp_le1 : 1 - p ≤ 1 := by linarith
        have hbase_t_nn : 0 ≤ 1 - (1 - p) ^ t := by
          have : (1 - p) ^ t ≤ 1 := pow_le_one₀ h1mp_nn h1mp_le1
          linarith
        calc noIndepProb (U \ I) t p
            ≤ ((((U \ I).card : ℝ) + 1) ^ t * (1 - (1 - p) ^ t) ^ s₀) ^ r := hIH
          _ ≤ (((U.card : ℝ) + 1) ^ t * (1 - (1 - p) ^ t) ^ s₀) ^ r := by gcongr
      have hleft_nn : 0 ≤ ∑ B ∈ (incEdges U I).powerset.filter (fun B => greedyIS B U = I),
          probWeight (incEdges U I) p B :=
        Finset.sum_nonneg (fun B _ => probWeight_nonneg hp0 hp1)
      have hright_nn : 0 ≤ noIndepProb (U \ I) t p :=
        Finset.sum_nonneg (fun C _ => probWeight_nonneg hp0 hp1)
      exact mul_le_mul hleft hright hright_nn (le_trans hleft_nn hleft)
    have hℐ_card : (ℐ.card : ℝ) ≤ ((U.card : ℝ) + 1) ^ t := by
      have hsub : ℐ ⊆ U.powerset.filter (fun I => I.card < t) := by
        intro I hI
        rw [mem_filter] at hI ⊢
        exact ⟨hI.1, hI.2.1⟩
      have hle : (ℐ.card : ℝ) ≤ ((U.powerset.filter (fun I => I.card < t)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      exact hle.trans (card_subsets_lt_le U t)
    have h1mp_nn : 0 ≤ 1 - p := by linarith
    have h1mp_le1 : 1 - p ≤ 1 := by linarith
    have hbase_t_nn : 0 ≤ 1 - (1 - p) ^ t := by
      have : (1 - p) ^ t ≤ 1 := pow_le_one₀ h1mp_nn h1mp_le1
      linarith
    calc noIndepProb U t p
        ≤ ∑ I ∈ ℐ, ((1 - (1 - p) ^ t) ^ s₀ *
            (((U.card : ℝ) + 1) ^ t * (1 - (1 - p) ^ t) ^ s₀) ^ r) :=
          h1.trans (Finset.sum_le_sum hterm)
      _ = (ℐ.card : ℝ) * ((1 - (1 - p) ^ t) ^ s₀ *
            (((U.card : ℝ) + 1) ^ t * (1 - (1 - p) ^ t) ^ s₀) ^ r) := by
          simp
      _ ≤ ((U.card : ℝ) + 1) ^ t * ((1 - (1 - p) ^ t) ^ s₀ *
            (((U.card : ℝ) + 1) ^ t * (1 - (1 - p) ^ t) ^ s₀) ^ r) := by
          gcongr
      _ = (((U.card : ℝ) + 1) ^ t * (1 - (1 - p) ^ t) ^ s₀) ^ (r + 1) := by
          rw [pow_succ']
          ring

/-- Alon–Sudakov Theorem 2.4 Part 1 (finite greedy-exposure regime): if `s₀ + r * t ≤ s`,
`1 ≤ t`, `1 ≤ K`, `0 ≤ p ≤ 1`, and both bad-event bounds are `< 1 / 2`, then there exists a graph
`G` on `Fin n` with `HasLocalIndependence G s t` and every independent set of size `≤ K`. -/
theorem exists_graph_greedy_regime {n s s₀ r t K : ℕ} {p : ℝ}
    (ht : 1 ≤ t) (hK : 1 ≤ K) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs : s₀ + r * t ≤ s)
    (hbad1 : (n : ℝ) ^ s * (((s : ℝ) + 1) ^ t * (1 - (1 - p) ^ t) ^ s₀) ^ r < 1 / 2)
    (hbad2 : ((n : ℝ) * Real.exp (-p * ((K : ℝ) - 1) / 2)) ^ K < 1 / 2) :
    ∃ G : SimpleGraph (Fin n), HasLocalIndependence G s t ∧
      ∀ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) → I.card ≤ K := by
  let B₁ : Finset (Sym2 (Fin n)) → Prop :=
    fun A => ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
      ∀ I ⊆ S, t ≤ I.card → ¬ Disjoint (A ∩ edgesIn S) (edgesIn I)
  let B₂ : Finset (Sym2 (Fin n)) → Prop :=
    fun A => ∃ I ∈ (Finset.univ : Finset (Fin n)).powersetCard K, Disjoint A (edgesIn I)
  have hb1 : ∑ A ∈ (allEdges n).powerset.filter B₁, probWeight (allEdges n) p A < 1 / 2 := by
    have h1 := sum_probWeight_exists_le ((Finset.univ : Finset (Fin n)).powersetCard s)
      (allEdges n) hp0 hp1
      (fun S A => ∀ I ⊆ S, t ≤ I.card → ¬ Disjoint (A ∩ edgesIn S) (edgesIn I))
    have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        ∑ A ∈ (allEdges n).powerset.filter
          (fun A => ∀ I ⊆ S, t ≤ I.card → ¬ Disjoint (A ∩ edgesIn S) (edgesIn I)),
          probWeight (allEdges n) p A ≤
        (((s : ℝ) + 1) ^ t * (1 - (1 - p) ^ t) ^ s₀) ^ r := by
      intro S hS
      rw [mem_powersetCard] at hS
      rw [sum_probWeight_restrict (edgesIn_subset_allEdges S) p
        (fun B => ∀ I ⊆ S, t ≤ I.card → ¬ Disjoint B (edgesIn I))]
      have hle := noIndepProb_le_pow s₀ t ht hp0 hp1 r S (hS.2.symm ▸ hs)
      simpa [noIndepProb, hS.2] using hle
    have hchoose_ns : (Nat.choose n s : ℝ) ≤ (n : ℝ) ^ s := by
      have hnat : Nat.choose n s ≤ n ^ s := by
        calc Nat.choose n s ≤ Nat.choose n s * Nat.factorial s :=
              Nat.le_mul_of_pos_right _ (Nat.factorial_pos s)
          _ = n.descFactorial s := by rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
          _ ≤ n ^ s := Nat.descFactorial_le_pow n s
      exact_mod_cast hnat
    have h1mp_nn : 0 ≤ 1 - p := by linarith
    have h1mp_le1 : 1 - p ≤ 1 := by linarith
    have hbase_t_nn : 0 ≤ 1 - (1 - p) ^ t := by
      have : (1 - p) ^ t ≤ 1 := pow_le_one₀ h1mp_nn h1mp_le1
      linarith
    calc ∑ A ∈ (allEdges n).powerset.filter B₁, probWeight (allEdges n) p A
        ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            (((s : ℝ) + 1) ^ t * (1 - (1 - p) ^ t) ^ s₀) ^ r :=
          h1.trans (Finset.sum_le_sum hterm)
      _ = (Nat.choose n s : ℝ) * (((s : ℝ) + 1) ^ t * (1 - (1 - p) ^ t) ^ s₀) ^ r := by
          simp [Finset.card_powersetCard]
      _ ≤ (n : ℝ) ^ s * (((s : ℝ) + 1) ^ t * (1 - (1 - p) ^ t) ^ s₀) ^ r := by gcongr
      _ < 1 / 2 := hbad1
  have hb2 : ∑ A ∈ (allEdges n).powerset.filter B₂, probWeight (allEdges n) p A < 1 / 2 :=
    (prob_exists_indep_card_ge hp0 hp1 hK).trans_lt hbad2
  obtain ⟨A, hA_pow, hnB1, hnB2⟩ := exists_avoid_two_bad hp0 hp1 B₁ B₂ (by linarith)
  have hA : A ⊆ allEdges n := mem_powerset.mp hA_pow
  refine ⟨graphOfEdges A, ?_, ?_⟩
  · intro S hSc
    by_contra hno
    push Not at hno
    refine hnB1 ⟨S, mem_powersetCard.mpr ⟨Finset.subset_univ S, hSc⟩, ?_⟩
    intro I hIS htI hdisj
    have hdisjA : Disjoint A (edgesIn I) := by
      rw [Finset.disjoint_left] at hdisj ⊢
      intro e heA heI
      exact hdisj (mem_inter.mpr ⟨heA, edgesIn_mono hIS heI⟩) heI
    exact hno I hIS htI ((graphOfEdges_isIndepSet_iff hA).mpr hdisjA)
  · intro I hIind
    by_contra hgt
    push Not at hgt
    obtain ⟨J, hJI, hJc⟩ := Finset.exists_subset_card_eq hgt.le
    have hJind : (graphOfEdges A).IsIndepSet (J : Set (Fin n)) :=
      fun u hu v hv huv => hIind (hJI hu) (hJI hv) huv
    exact hnB2 ⟨J, mem_powersetCard.mpr ⟨Finset.subset_univ J, hJc⟩,
      (graphOfEdges_isIndepSet_iff hA).mp hJind⟩

end GreedyExposureInduction

end Erdos804
