import Jsp000661.Defs
import Jsp000661.LowerBound
import Jsp000661.RandomGraph

/-!
# JSP-000661 (Erdős Problem #804) — First Probabilistic Upper Bound (Alon–Sudakov Theorem 2.3)

We prove:
1. An elementary, self-contained Turán/Caro–Wei independence number lower bound (`turan_indep_exists`):
   every vertex subset `S` of a graph with edge set `A` contains an independent set `I ⊆ S` with
   `|S|^2 ≤ |I| * (2 * |A ∩ edgesIn S| + |S|)`.
2. Finite `G(n, p)` union bounds for both bad events:
   - having an independent set of size `K` (`prob_exists_indep_card_ge`), and
   - having an `s`-subset with at least `L` edges (`prob_exists_dense_subset`).
3. Combining these via `exists_avoid_two_bad` yields `exists_graph_turan_regime`, giving
   `f ⌊(log n)^2⌋₊ n ≤ C₂ * (log n)^2` for all sufficiently large `n`.
-/

namespace Erdos804

open Real Finset

section TuranIndep

/-- Sum of degrees inside `S` equals twice the number of edges inside `S`. -/
lemma sum_degIn_eq_two_mul_card {n : ℕ} {A : Finset (Sym2 (Fin n))} (hA : A ⊆ allEdges n)
    (S : Finset (Fin n)) :
    ∑ v ∈ S, (S.filter (fun u => s(v, u) ∈ A)).card = 2 * (A ∩ edgesIn S).card := by
  have h1 : ∀ v ∈ S, (S.filter (fun u => s(v, u) ∈ A)).card =
      ((A ∩ edgesIn S).filter (fun e => v ∈ e)).card := by
    intro v hv
    apply Finset.card_bij (fun u _ => s(v, u))
    · intro u hu
      rw [mem_filter] at hu ⊢
      have hne : v ≠ u := by
        have hnd := (mem_filter.mp (hA hu.2)).2
        simpa [Sym2.mk_isDiag_iff] using hnd
      exact ⟨mem_inter.mpr ⟨hu.2, mem_edgesIn_pair.mpr ⟨hne, hv, hu.1⟩⟩, Sym2.mem_mk_left v u⟩
    · intro u₁ _ u₂ _ heq
      have h := Sym2.eq_iff.mp heq
      rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · intro e he
      rw [mem_filter, mem_inter] at he
      induction e using Sym2.ind with
      | _ u w =>
        rw [mem_edgesIn_pair] at he
        rcases Sym2.mem_iff.mp he.2 with rfl | rfl
        · exact ⟨w, mem_filter.mpr ⟨he.1.2.2.2, he.1.1⟩, rfl⟩
        · refine ⟨u, mem_filter.mpr ⟨he.1.2.2.1, ?_⟩, Sym2.eq_swap⟩
          rw [Sym2.eq_swap]
          exact he.1.1
  rw [Finset.sum_congr rfl h1]
  have hswap : ∑ v ∈ S, ((A ∩ edgesIn S).filter (fun e => v ∈ e)).card =
      ∑ e ∈ A ∩ edgesIn S, (S.filter (fun v => v ∈ e)).card := by
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap]
  have h2 : ∀ e ∈ A ∩ edgesIn S, (S.filter (fun v => v ∈ e)).card = 2 := by
    intro e he
    rw [mem_inter] at he
    induction e using Sym2.ind with
    | _ u w =>
      rw [mem_edgesIn_pair] at he
      have hset : S.filter (fun v => v ∈ s(u, w)) = {u, w} := by
        ext v
        simp only [mem_filter, Sym2.mem_iff, mem_insert, mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> [exact he.2.2.1; exact he.2.2.2], h⟩⟩
      rw [hset, Finset.card_pair he.2.1]
  rw [Finset.sum_congr rfl h2]
  simp [mul_comm]

/-- Counting edges incident to `W ⊆ S`: the sum of `S`-degrees over `W` is at most twice the
number of edges of `S` not contained in `S \ W`. -/
lemma sum_degIn_subset_le_two_mul_removed {n : ℕ} {A : Finset (Sym2 (Fin n))} (hA : A ⊆ allEdges n)
    {S W : Finset (Fin n)} (hWS : W ⊆ S) :
    ∑ v ∈ W, (S.filter (fun u => s(v, u) ∈ A)).card ≤
      2 * ((A ∩ edgesIn S) \ (A ∩ edgesIn (S \ W))).card := by
  set D := (A ∩ edgesIn S) \ (A ∩ edgesIn (S \ W))
  have h1 : ∀ v ∈ W, (S.filter (fun u => s(v, u) ∈ A)).card ≤ (D.filter (fun e => v ∈ e)).card := by
    intro v hv
    apply Finset.card_le_card_of_injOn (fun u => s(v, u))
    · intro u hu
      rw [mem_coe, mem_filter] at hu
      rw [mem_coe, mem_filter]
      have hne : v ≠ u := by
        have hnd := (mem_filter.mp (hA hu.2)).2
        simpa [Sym2.mk_isDiag_iff] using hnd
      refine ⟨mem_sdiff.mpr ⟨mem_inter.mpr ⟨hu.2, mem_edgesIn_pair.mpr ⟨hne, hWS hv, hu.1⟩⟩, ?_⟩,
        Sym2.mem_mk_left v u⟩
      intro hmem
      rw [mem_inter, mem_edgesIn_pair] at hmem
      exact (Finset.mem_sdiff.mp hmem.2.2.1).2 hv
    · intro u₁ _ u₂ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  calc ∑ v ∈ W, (S.filter (fun u => s(v, u) ∈ A)).card
      ≤ ∑ v ∈ W, (D.filter (fun e => v ∈ e)).card := Finset.sum_le_sum h1
    _ = ∑ e ∈ D, (W.filter (fun v => v ∈ e)).card := by
        simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        exact Finset.sum_comm
    _ ≤ ∑ _e ∈ D, 2 := by
        apply Finset.sum_le_sum
        intro e he
        induction e using Sym2.ind with
        | _ u w =>
          have hsub : W.filter (fun v => v ∈ s(u, w)) ⊆ {u, w} := by
            intro v hv
            rw [mem_filter, Sym2.mem_iff] at hv
            simp [hv.2]
          exact (Finset.card_le_card hsub).trans Finset.card_le_two
    _ = 2 * D.card := by simp [mul_comm]

/-- Self-contained Turán / Caro–Wei independence bound: every vertex subset `S` contains an
independent set `I ⊆ S` with `|S|^2 ≤ |I| * (2 * |A ∩ edgesIn S| + |S|)`. -/
lemma turan_indep_exists {n : ℕ} {A : Finset (Sym2 (Fin n))} (hA : A ⊆ allEdges n) :
    ∀ S : Finset (Fin n),
      ∃ I ⊆ S, Disjoint A (edgesIn I) ∧
        (S.card : ℝ) ^ 2 ≤ (I.card : ℝ) * (2 * ((A ∩ edgesIn S).card : ℝ) + (S.card : ℝ)) := by
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h m ih =>
    subst hcard
    by_cases hSne : S.Nonempty
    · let deg : Fin n → ℕ := fun v => (S.filter (fun u => s(v, u) ∈ A)).card
      obtain ⟨v₀, hv₀S, hv₀min⟩ := Finset.exists_min_image S deg hSne
      set d := deg v₀
      set N := S.filter (fun u => s(v₀, u) ∈ A)
      have hv₀_not_N : v₀ ∉ N := by
        intro hmem
        rw [mem_filter] at hmem
        have hnd := (mem_filter.mp (hA hmem.2)).2
        exact hnd rfl
      set W := insert v₀ N
      have hWS : W ⊆ S := Finset.insert_subset_iff.mpr ⟨hv₀S, Finset.filter_subset _ _⟩
      have hWcard : W.card = d + 1 := by
        rw [Finset.card_insert_of_notMem hv₀_not_N]
      set R := S \ W
      have hRcard : R.card + (d + 1) = S.card := by
        rw [Finset.card_sdiff_of_subset hWS, hWcard]
        have hle : d + 1 ≤ S.card := hWcard ▸ Finset.card_le_card hWS
        omega
      -- Degree lower bound on all vertices of `W`
      have hW_deg : (d + 1) * d ≤ 2 * ((A ∩ edgesIn S).card - (A ∩ edgesIn R).card) := by
        have hsub : A ∩ edgesIn R ⊆ A ∩ edgesIn S :=
          Finset.inter_subset_inter_left (edgesIn_mono Finset.sdiff_subset)
        have hcard_sdiff : ((A ∩ edgesIn S) \ (A ∩ edgesIn R)).card =
            (A ∩ edgesIn S).card - (A ∩ edgesIn R).card :=
          Finset.card_sdiff_of_subset hsub
        rw [← hcard_sdiff]
        calc (d + 1) * d = ∑ _v ∈ W, d := by rw [Finset.sum_const, hWcard, smul_eq_mul]
          _ ≤ ∑ v ∈ W, deg v := Finset.sum_le_sum (fun v hv => hv₀min v (hWS hv))
          _ ≤ 2 * ((A ∩ edgesIn S) \ (A ∩ edgesIn R)).card :=
              sum_degIn_subset_le_two_mul_removed hA hWS
      have hEdge_le : (A ∩ edgesIn R).card ≤ (A ∩ edgesIn S).card :=
        Finset.card_le_card (Finset.inter_subset_inter_left (edgesIn_mono Finset.sdiff_subset))
      by_cases hRne : R.Nonempty
      · have hRlt : R.card < S.card := by omega
        obtain ⟨J, hJR, hJind, hJbound⟩ := ih R.card hRlt R rfl
        have hv₀_not_J : v₀ ∉ J := fun h => (Finset.mem_sdiff.mp (hJR h)).2 (mem_insert_self v₀ N)
        refine ⟨insert v₀ J, Finset.insert_subset_iff.mpr ⟨hv₀S, hJR.trans Finset.sdiff_subset⟩, ?_, ?_⟩
        · rw [Finset.disjoint_left]
          intro e heA heI
          induction e using Sym2.ind with
          | _ u w =>
            rw [mem_edgesIn_pair] at heI
            rcases Finset.mem_insert.mp heI.2.1 with rfl | huJ <;>
            rcases Finset.mem_insert.mp heI.2.2 with rfl | hwJ
            · exact heI.1 rfl
            · have hwR := Finset.mem_sdiff.mp (hJR hwJ)
              exact hwR.2 (Finset.mem_insert_of_mem (mem_filter.mpr ⟨hwR.1, heA⟩))
            · have huR := Finset.mem_sdiff.mp (hJR huJ)
              have heA' : s(w, u) ∈ A := by rw [Sym2.eq_swap]; exact heA
              exact huR.2 (Finset.mem_insert_of_mem (mem_filter.mpr ⟨huR.1, heA'⟩))
            · exact Finset.disjoint_left.mp hJind heA (mem_edgesIn_pair.mpr ⟨heI.1, huJ, hwJ⟩)
        · rw [Finset.card_insert_of_notMem hv₀_not_J, Nat.cast_add, Nat.cast_one]
          set x : ℝ := (d : ℝ) + 1
          set E_S : ℝ := 2 * ((A ∩ edgesIn S).card : ℝ) + (S.card : ℝ)
          set E_R : ℝ := 2 * ((A ∩ edgesIn R).card : ℝ) + (R.card : ℝ)
          have hE_R_pos : 0 < E_R := by
            have hRpos : (0 : ℝ) < (R.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRne)
            positivity
          have hScard_eq : (S.card : ℝ) = (R.card : ℝ) + x := by
            have : (R.card : ℝ) + ((d : ℝ) + 1) = (S.card : ℝ) := by exact_mod_cast hRcard
            linarith
          have hE_diff : E_R + x ^ 2 ≤ E_S := by
            have hW_real : ((d : ℝ) + 1) * (d : ℝ) ≤
                2 * (((A ∩ edgesIn S).card : ℝ) - ((A ∩ edgesIn R).card : ℝ)) := by
              have hcast : (((d + 1) * d : ℕ) : ℝ) ≤
                  ((2 * ((A ∩ edgesIn S).card - (A ∩ edgesIn R).card) : ℕ) : ℝ) := by
                exact_mod_cast hW_deg
              rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat,
                  Nat.cast_sub hEdge_le] at hcast
              exact hcast
            dsimp only [E_R, E_S, x]
            nlinarith [hScard_eq, hW_real]
          have hE_S_sub_pos : 0 < E_S - x ^ 2 := by linarith
          -- Pure algebra: `((J.card + 1) * E_S) ≥ S.card^2` via `(E_S - S.card * x)^2 ≥ 0`.
          have hJ_ge : (R.card : ℝ) ^ 2 ≤ (J.card : ℝ) * (E_S - x ^ 2) := by
            calc (R.card : ℝ) ^ 2 ≤ (J.card : ℝ) * E_R := hJbound
              _ ≤ (J.card : ℝ) * (E_S - x ^ 2) := by gcongr; linarith
          have hsq : 0 ≤ (E_S - (S.card : ℝ) * x) ^ 2 := sq_nonneg _
          have hkey : (S.card : ℝ) ^ 2 * (E_S - x ^ 2) ≤
              ((J.card : ℝ) + 1) * E_S * (E_S - x ^ 2) := by
            have h1 : (S.card : ℝ) ^ 2 * (E_S - x ^ 2) ≤
                ((R.card : ℝ) ^ 2 + (E_S - x ^ 2)) * E_S := by
              rw [hScard_eq] at hsq ⊢
              nlinarith
            have h2 : ((R.card : ℝ) ^ 2 + (E_S - x ^ 2)) * E_S ≤
                ((J.card : ℝ) * (E_S - x ^ 2) + (E_S - x ^ 2)) * E_S := by
              have hES_nn : 0 ≤ E_S := by positivity
              nlinarith
            linarith
          exact le_of_mul_le_mul_right hkey hE_S_sub_pos
      · -- `R = ∅`, so `S.card = d + 1`; take `I = {v₀}`.
        rw [Finset.not_nonempty_iff_eq_empty] at hRne
        have hScard_eq : S.card = d + 1 := by
          rw [hRne, Finset.card_empty, zero_add] at hRcard
          exact hRcard.symm
        refine ⟨{v₀}, Finset.singleton_subset_iff.mpr hv₀S, ?_, ?_⟩
        · rw [Finset.disjoint_left]
          intro e _ he
          induction e using Sym2.ind with
          | _ u w =>
            rw [mem_edgesIn_pair] at he
            simp only [Finset.mem_singleton] at he
            exact he.1 (he.2.1.trans he.2.2.symm)
        · have hsum_ge : S.card * d ≤ 2 * (A ∩ edgesIn S).card := by
            rw [← sum_degIn_eq_two_mul_card hA S]
            calc S.card * d = ∑ _v ∈ S, d := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ ∑ v ∈ S, deg v := Finset.sum_le_sum (fun v hv => hv₀min v hv)
          have hsum_real : (S.card : ℝ) * (d : ℝ) ≤ 2 * ((A ∩ edgesIn S).card : ℝ) := by
            exact_mod_cast hsum_ge
          have hSc : (S.card : ℝ) = (d : ℝ) + 1 := by exact_mod_cast hScard_eq
          simp only [Finset.card_singleton, Nat.cast_one, one_mul]
          nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      subst hSne
      refine ⟨∅, Subset.rfl, ?_, by simp⟩
      rw [Finset.disjoint_left]
      intro e _ he
      induction e using Sym2.ind with
      | _ u w =>
        exact (Finset.notMem_empty u) (mem_edgesIn_pair.mp he).2.1

end TuranIndep

section RandomGraphUpperBounds

open scoped Classical

/-- Upper bound on the probability weight that `graphOfEdges A` has an independent set of size
`K`: `≤ (n * exp (-p * (K - 1) / 2)) ^ K`. -/
lemma prob_exists_indep_card_ge {n K : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hK : 1 ≤ K) :
    ∑ A ∈ (allEdges n).powerset.filter
        (fun A => ∃ I ∈ (Finset.univ : Finset (Fin n)).powersetCard K, Disjoint A (edgesIn I)),
      probWeight (allEdges n) p A ≤
      ((n : ℝ) * Real.exp (-p * ((K : ℝ) - 1) / 2)) ^ K := by
  have h1 := sum_probWeight_exists_le ((Finset.univ : Finset (Fin n)).powersetCard K)
    (allEdges n) hp0 hp1 (fun I A => Disjoint A (edgesIn I))
  have hterm : ∀ I ∈ (Finset.univ : Finset (Fin n)).powersetCard K,
      ∑ A ∈ (allEdges n).powerset.filter (fun A => Disjoint A (edgesIn I)),
        probWeight (allEdges n) p A = (1 - p) ^ Nat.choose K 2 := by
    intro I hI
    rw [mem_powersetCard] at hI
    rw [sum_probWeight_disjoint (edgesIn_subset_allEdges I) p, card_edgesIn, hI.2]
  rw [Finset.sum_congr rfl hterm] at h1
  simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h1
  have hchoose_le : (Nat.choose n K : ℝ) ≤ (n : ℝ) ^ K := by
    have hnat : Nat.choose n K ≤ n ^ K := by
      calc Nat.choose n K ≤ Nat.choose n K * Nat.factorial K :=
            Nat.le_mul_of_pos_right _ (Nat.factorial_pos K)
        _ = n.descFactorial K := by rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
        _ ≤ n ^ K := Nat.descFactorial_le_pow n K
    exact_mod_cast hnat
  have h1mp_le : 1 - p ≤ Real.exp (-p) := by
    have := Real.add_one_le_exp (-p)
    linarith
  have h1mp_nn : 0 ≤ 1 - p := by linarith
  have hchoose2 : (Nat.choose K 2 : ℝ) = (K : ℝ) * ((K : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    have hdiv : 2 ∣ K * (K - 1) := Nat.even_mul_pred_self K |>.two_dvd
    have hcast : ((K * (K - 1) / 2 : ℕ) : ℝ) * 2 = ((K * (K - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdiv
    rw [Nat.cast_mul, Nat.cast_sub hK, Nat.cast_one] at hcast
    linarith
  have hexp_pow : (1 - p) ^ Nat.choose K 2 ≤ (Real.exp (-p * ((K : ℝ) - 1) / 2)) ^ K := by
    calc (1 - p) ^ Nat.choose K 2
        ≤ (Real.exp (-p)) ^ Nat.choose K 2 := pow_le_pow_left₀ h1mp_nn h1mp_le _
      _ = Real.exp ((Nat.choose K 2 : ℝ) * (-p)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp ((K : ℝ) * (-p * ((K : ℝ) - 1) / 2)) := by
          congr 1
          rw [hchoose2]
          ring
      _ = (Real.exp (-p * ((K : ℝ) - 1) / 2)) ^ K := by rw [Real.exp_nat_mul]
  calc ∑ A ∈ (allEdges n).powerset.filter
          (fun A => ∃ I ∈ (Finset.univ : Finset (Fin n)).powersetCard K, Disjoint A (edgesIn I)),
        probWeight (allEdges n) p A
      ≤ (Nat.choose n K : ℝ) * (1 - p) ^ Nat.choose K 2 := h1
    _ ≤ (n : ℝ) ^ K * (Real.exp (-p * ((K : ℝ) - 1) / 2)) ^ K := by gcongr
    _ = ((n : ℝ) * Real.exp (-p * ((K : ℝ) - 1) / 2)) ^ K := by rw [mul_pow]

/-- Upper bound on the probability weight that some `s`-subset spans at least `L` edges:
`≤ n^s * (e * s^2 * p / (2 * L)) ^ L`. -/
lemma prob_exists_dense_subset {n s L : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hL : 1 ≤ L) :
    ∑ A ∈ (allEdges n).powerset.filter
        (fun A => ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, L ≤ (A ∩ edgesIn S).card),
      probWeight (allEdges n) p A ≤
      (n : ℝ) ^ s * (Real.exp 1 * (s : ℝ) ^ 2 * p / (2 * (L : ℝ))) ^ L := by
  have h1 := sum_probWeight_exists_le ((Finset.univ : Finset (Fin n)).powersetCard s)
    (allEdges n) hp0 hp1 (fun S A => L ≤ (A ∩ edgesIn S).card)
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
      ∑ A ∈ (allEdges n).powerset.filter (fun A => L ≤ (A ∩ edgesIn S).card),
        probWeight (allEdges n) p A ≤
      (Real.exp 1 * (s : ℝ) ^ 2 * p / (2 * (L : ℝ))) ^ L := by
    intro S hS
    rw [mem_powersetCard] at hS
    have htail := sum_probWeight_card_ge (edgesIn_subset_allEdges S) hp0 hp1 L
    rw [card_edgesIn, hS.2] at htail
    have hch2 : (Nat.choose s 2 : ℝ) ≤ (s : ℝ) ^ 2 / 2 := by
      have hnat : 2 * Nat.choose s 2 ≤ s ^ 2 := by
        rw [Nat.choose_two_right]
        have hdiv : 2 ∣ s * (s - 1) := Nat.even_mul_pred_self s |>.two_dvd
        rw [mul_comm, Nat.div_mul_cancel hdiv]
        have : s - 1 ≤ s := Nat.sub_le s 1
        nlinarith
      have hreal : 2 * (Nat.choose s 2 : ℝ) ≤ (s : ℝ) ^ 2 := by exact_mod_cast hnat
      linarith
    have hchL := choose_le_exp_pow (s := Nat.choose s 2) hL
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    calc ∑ A ∈ (allEdges n).powerset.filter (fun A => L ≤ (A ∩ edgesIn S).card),
          probWeight (allEdges n) p A
        ≤ (Nat.choose (Nat.choose s 2) L : ℝ) * p ^ L := htail
      _ ≤ (Real.exp 1 * (Nat.choose s 2 : ℝ) / (L : ℝ)) ^ L * p ^ L := by gcongr
      _ = (Real.exp 1 * (Nat.choose s 2 : ℝ) * p / (L : ℝ)) ^ L := by
          rw [← mul_pow]
          congr 1
          ring
      _ ≤ (Real.exp 1 * ((s : ℝ) ^ 2 / 2) * p / (L : ℝ)) ^ L := by gcongr
      _ = (Real.exp 1 * (s : ℝ) ^ 2 * p / (2 * (L : ℝ))) ^ L := by
          congr 1
          ring
  have hsum_le : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
      ∑ A ∈ (allEdges n).powerset.filter (fun A => L ≤ (A ∩ edgesIn S).card),
        probWeight (allEdges n) p A ≤
      (Nat.choose n s : ℝ) * (Real.exp 1 * (s : ℝ) ^ 2 * p / (2 * (L : ℝ))) ^ L := by
    calc _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
              (Real.exp 1 * (s : ℝ) ^ 2 * p / (2 * (L : ℝ))) ^ L := Finset.sum_le_sum hterm
      _ = (Nat.choose n s : ℝ) * (Real.exp 1 * (s : ℝ) ^ 2 * p / (2 * (L : ℝ))) ^ L := by
          simp [Finset.card_powersetCard]
  have hchoose_ns : (Nat.choose n s : ℝ) ≤ (n : ℝ) ^ s := by
    have hnat : Nat.choose n s ≤ n ^ s := by
      calc Nat.choose n s ≤ Nat.choose n s * Nat.factorial s :=
            Nat.le_mul_of_pos_right _ (Nat.factorial_pos s)
        _ = n.descFactorial s := by rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
        _ ≤ n ^ s := Nat.descFactorial_le_pow n s
    exact_mod_cast hnat
  calc _ ≤ (Nat.choose n s : ℝ) * (Real.exp 1 * (s : ℝ) ^ 2 * p / (2 * (L : ℝ))) ^ L :=
        h1.trans hsum_le
    _ ≤ (n : ℝ) ^ s * (Real.exp 1 * (s : ℝ) ^ 2 * p / (2 * (L : ℝ))) ^ L := by gcongr

/-- Alon–Sudakov Theorem 2.3 (finite Turán regime): if `p ∈ [0, 1]`, `L, K ≥ 1`,
`t * (2 * L + s) ≤ s^2`, and both union bounds are `< 1 / 2`, then there exists a graph `G` on
`Fin n` with `HasLocalIndependence G s t` and every independent set of `G` has size `≤ K`. -/
theorem exists_graph_turan_regime {n s t K L : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hturan : (t : ℝ) * (2 * (L : ℝ) + (s : ℝ)) ≤ (s : ℝ) ^ 2)
    (hbad1 : (n : ℝ) ^ s * (Real.exp 1 * (s : ℝ) ^ 2 * p / (2 * (L : ℝ))) ^ L < 1 / 2)
    (hbad2 : ((n : ℝ) * Real.exp (-p * ((K : ℝ) - 1) / 2)) ^ K < 1 / 2) :
    ∃ G : SimpleGraph (Fin n), HasLocalIndependence G s t ∧
      ∀ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) → I.card ≤ K := by
  let B₁ : Finset (Sym2 (Fin n)) → Prop :=
    fun A => ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, L ≤ (A ∩ edgesIn S).card
  let B₂ : Finset (Sym2 (Fin n)) → Prop :=
    fun A => ∃ I ∈ (Finset.univ : Finset (Fin n)).powersetCard K, Disjoint A (edgesIn I)
  have hb1 : ∑ A ∈ (allEdges n).powerset.filter B₁, probWeight (allEdges n) p A < 1 / 2 :=
    (prob_exists_dense_subset hp0 hp1 hL).trans_lt hbad1
  have hb2 : ∑ A ∈ (allEdges n).powerset.filter B₂, probWeight (allEdges n) p A < 1 / 2 :=
    (prob_exists_indep_card_ge hp0 hp1 hK).trans_lt hbad2
  obtain ⟨A, hA_pow, hnB1, hnB2⟩ := exists_avoid_two_bad hp0 hp1 B₁ B₂ (by linarith)
  have hA : A ⊆ allEdges n := mem_powerset.mp hA_pow
  refine ⟨graphOfEdges A, ?_, ?_⟩
  · intro S hSc
    have hS_lt : (A ∩ edgesIn S).card < L := by
      by_contra hge
      push Not at hge
      exact hnB1 ⟨S, mem_powersetCard.mpr ⟨Finset.subset_univ S, hSc⟩, hge⟩
    obtain ⟨I, hIS, hIdisj, hIbound⟩ := turan_indep_exists hA S
    refine ⟨I, hIS, ?_, (graphOfEdges_isIndepSet_iff hA).mpr hIdisj⟩
    have hden_pos : (0 : ℝ) < 2 * (L : ℝ) + (s : ℝ) := by
      have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    have hS_le : 2 * ((A ∩ edgesIn S).card : ℝ) + (s : ℝ) ≤ 2 * (L : ℝ) + (s : ℝ) := by
      have : ((A ∩ edgesIn S).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hS_lt.le
      linarith
    rw [hSc] at hIbound
    have ht_le_I : (t : ℝ) * (2 * (L : ℝ) + (s : ℝ)) ≤ (I.card : ℝ) * (2 * (L : ℝ) + (s : ℝ)) := by
      calc (t : ℝ) * (2 * (L : ℝ) + (s : ℝ))
          ≤ (s : ℝ) ^ 2 := hturan
        _ ≤ (I.card : ℝ) * (2 * ((A ∩ edgesIn S).card : ℝ) + (s : ℝ)) := hIbound
        _ ≤ (I.card : ℝ) * (2 * (L : ℝ) + (s : ℝ)) := by gcongr
    have hreal : (t : ℝ) ≤ (I.card : ℝ) := le_of_mul_le_mul_right ht_le_I hden_pos
    exact_mod_cast hreal
  · intro I hIind
    by_contra hgt
    push Not at hgt
    obtain ⟨J, hJI, hJc⟩ := Finset.exists_subset_card_eq hgt.le
    have hJind : (graphOfEdges A).IsIndepSet (J : Set (Fin n)) :=
      fun u hu v hv huv => hIind (hJI hu) (hJI hv) huv
    exact hnB2 ⟨J, mem_powersetCard.mpr ⟨Finset.subset_univ J, hJc⟩,
      (graphOfEdges_isIndepSet_iff hA).mp hJind⟩

end RandomGraphUpperBounds

end Erdos804
