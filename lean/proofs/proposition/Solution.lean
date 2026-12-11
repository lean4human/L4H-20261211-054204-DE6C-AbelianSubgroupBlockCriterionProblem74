import Target

open scoped IsMulCommutative

universe v w

/-- Erdős–Ginzburg–Ziv in a finite cyclic group, transferred from `ZMod`. -/
theorem wp_egz_cyclic {K : Type v} [CommGroup K] (hc : IsCyclic K) {ι : Type w}
    (s : Finset ι) (f : ι → K) (hs : 2 * Nat.card K - 1 ≤ s.card) :
    ∃ t ⊆ s, t.card = Nat.card K ∧ ∏ i ∈ t, f i = 1 := by
  classical
  let e : K ≃* Multiplicative (ZMod (Nat.card K)) := (zmodCyclicMulEquiv hc).symm
  obtain ⟨t, hts, htc, hsum⟩ :=
    ZMod.erdos_ginzburg_ziv (s := s) (fun i => Multiplicative.toAdd (e (f i))) hs
  refine ⟨t, hts, htc, ?_⟩
  apply e.injective
  rw [map_prod, map_one]
  apply Multiplicative.toAdd.injective
  rw [toAdd_prod]
  simpa using hsum

/-- Erdős–Ginzburg–Ziv for every finite commutative group, by induction on the order:
split off a subgroup of prime order and use the quotient. -/
theorem wp_egz (n : ℕ) : ∀ (K : Type v) [CommGroup K] [Finite K], Nat.card K = n →
    ∀ {ι : Type w} (s : Finset ι) (f : ι → K), 2 * n - 1 ≤ s.card →
    ∃ t ⊆ s, t.card = n ∧ ∏ i ∈ t, f i = 1 := by
  refine Nat.strong_induction_on n ?_
  intro n ih K _ _ hK ι s f hs
  classical
  have hpos : 0 < Nat.card K := Nat.card_pos
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have hn1 : n = 1 := by omega
    subst hn1
    have hsub : Subsingleton K := (Nat.card_eq_one_iff_unique.1 hK).1
    obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (show 1 ≤ s.card by omega)
    exact ⟨t, hts, htc, Subsingleton.elim _ _⟩
  · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    have := Fact.mk hp
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := K) p (hK ▸ hpn)
    obtain ⟨N, hN⟩ : ∃ N : Subgroup K, Nat.card N = p :=
      ⟨Subgroup.zpowers g, by rw [Nat.card_zpowers, hg]⟩
    have hNcyc : IsCyclic N := isCyclic_of_prime_card hN
    obtain ⟨b, hb⟩ : ∃ b, Nat.card (K ⧸ N) = b := ⟨_, rfl⟩
    have hbp : b * p = n := by
      rw [← hN, ← hK, ← hb]
      exact N.index_mul_card
    have hp2 : 2 ≤ p := hp.two_le
    have hb1 : 1 ≤ b := by
      rw [← hb]
      exact Nat.card_pos
    have hbn : b < n := by
      rw [← hbp]
      nlinarith
    have hQ : ∀ (s' : Finset ι) (f' : ι → K ⧸ N), 2 * b - 1 ≤ s'.card →
        ∃ t ⊆ s', t.card = b ∧ ∏ i ∈ t, f' i = 1 :=
      fun s' f' h => ih b hbn (K ⧸ N) hb s' f' h
    have key : ∀ k ≤ 2 * p - 1, ∃ F : Finset (Finset ι), F.card = k ∧
        (F : Set (Finset ι)).Pairwise Disjoint ∧
        ∀ ⦃T⦄, T ∈ F → T ⊆ s ∧ T.card = b ∧ ∏ i ∈ T, f i ∈ N := by
      intro k hk
      induction k with
      | zero => exact ⟨∅, by simp⟩
      | succ k ihk =>
        obtain ⟨F, hFc, hFd, hF⟩ := ihk (Nat.le_of_succ_le hk)
        have hU : (F.biUnion id).card ≤ k * b := by
          calc (F.biUnion id).card ≤ ∑ T ∈ F, (id T).card := Finset.card_biUnion_le
            _ = k * b := by
              simp only [id_eq]
              rw [Finset.sum_const_nat (fun T hT => (hF hT).2.1), hFc]
        have hrem : 2 * b - 1 ≤ (s \ F.biUnion id).card := by
          have h1 : s.card - (F.biUnion id).card ≤ (s \ F.biUnion id).card :=
            Finset.le_card_sdiff _ _
          have h2 : k * b + 2 * b ≤ 2 * (b * p) := by
            have := Nat.mul_le_mul_right b (show k + 2 ≤ 2 * p by omega)
            nlinarith [this]
          have h3 : 2 * (b * p) - 1 ≤ s.card := by rw [hbp]; exact hs
          omega
        obtain ⟨T, hTs, hTc, hTp⟩ := hQ (s \ F.biUnion id) (fun i => (f i : K ⧸ N)) hrem
        have hTp' : ∏ i ∈ T, f i ∈ N :=
          (QuotientGroup.eq_one_iff _).1 ((map_prod (QuotientGroup.mk' N) f T).trans hTp)
        have hTdisj : ∀ T' ∈ F, Disjoint T T' := fun T' hT' =>
          Finset.sdiff_disjoint.mono hTs (Finset.subset_biUnion_of_mem id hT')
        have hTF : T ∉ F := by
          intro hT
          have h0 := hTdisj T hT
          rw [Finset.disjoint_self_iff_empty] at h0
          rw [h0, Finset.card_empty] at hTc
          omega
        refine ⟨F.cons T hTF, by rw [Finset.card_cons, hFc], ?_, ?_⟩
        · simp only [Finset.cons_eq_insert, Finset.coe_insert, Set.pairwise_insert_of_symm,
            Finset.mem_coe, ne_eq]
          exact ⟨hFd, fun T' hT' _ => hTdisj T' hT'⟩
        · simp only [Finset.cons_eq_insert, Finset.mem_insert, forall_eq_or_imp]
          exact ⟨⟨hTs.trans Finset.sdiff_subset, hTc, hTp'⟩, fun T' hT' => hF hT'⟩
    obtain ⟨F, hFc, hFd, hF⟩ := key (2 * p - 1) le_rfl
    let g' : Finset ι → N := fun T => if h : ∏ i ∈ T, f i ∈ N then ⟨_, h⟩ else 1
    obtain ⟨J, hJF, hJc, hJ⟩ := wp_egz_cyclic hNcyc F g' (by rw [hN, hFc])
    have hJd : (J : Set (Finset ι)).PairwiseDisjoint id := hFd.mono hJF
    refine ⟨J.biUnion id, Finset.biUnion_subset.2 fun T hT => (hF (hJF hT)).1, ?_, ?_⟩
    · rw [Finset.card_biUnion hJd]
      simp only [id_eq]
      rw [Finset.sum_const_nat fun T hT => (hF (hJF hT)).2.1, hJc, hN, mul_comm]
      exact hbp
    · rw [Finset.prod_biUnion hJd]
      have hcoe : ∀ T ∈ J, ∏ i ∈ id T, f i = ((g' T : N) : K) := by
        intro T hT
        have hm := (hF (hJF hT)).2.2
        simp [g', hm]
      rw [Finset.prod_congr rfl hcoe]
      have h2 := congrArg Subtype.val hJ
      simpa using h2

/-- Multiset form of the group Erdős–Ginzburg–Ziv theorem. -/
theorem wp_egz_multiset {K : Type v} [CommGroup K] [Finite K] (A : Multiset K)
    (hA : 2 * Nat.card K - 1 ≤ Multiset.card A) :
    ∃ t ≤ A, Multiset.card t = Nat.card K ∧ t.prod = 1 := by
  classical
  obtain ⟨t, hts, htc, htp⟩ :=
    wp_egz (Nat.card K) K rfl A.toEnumFinset Prod.fst (by simpa using hA)
  refine ⟨t.1.map Prod.fst, Multiset.map_fst_le_of_subset_toEnumFinset hts, by simpa using htc, ?_⟩
  exact htp

/-- A product-one multiset of size `(k+1)|K|` splits into `k+1` product-one blocks of size `|K|`. -/
theorem wp_partition {K : Type v} [CommGroup K] [Finite K] (k : ℕ) :
    ∀ A : Multiset K, Multiset.card A = (k + 1) * Nat.card K → A.prod = 1 →
      ∃ B : Multiset (Multiset K), Multiset.card B = k + 1 ∧ B.sum = A ∧
        ∀ b ∈ B, Multiset.card b = Nat.card K ∧ b.prod = 1 := by
  classical
  induction k with
  | zero =>
    intro A hA hp
    refine ⟨{A}, by simp, by simp, ?_⟩
    intro b hb
    rw [Multiset.mem_singleton] at hb
    subst hb
    exact ⟨by simpa using hA, hp⟩
  | succ k ih =>
    intro A hA hp
    have hpos : 0 < Nat.card K := Nat.card_pos
    obtain ⟨t, htA, htc, htp⟩ := wp_egz_multiset A (by
      rw [hA, show (k + 1 + 1) * Nat.card K = k * Nat.card K + 2 * Nat.card K by ring]
      omega)
    have hrest : t + (A - t) = A := add_tsub_cancel_of_le htA
    have hcard : Multiset.card (A - t) = (k + 1) * Nat.card K := by
      rw [Multiset.card_sub htA, hA, htc,
        show (k + 1 + 1) * Nat.card K = (k + 1) * Nat.card K + Nat.card K by ring]
      omega
    have hprod : (A - t).prod = 1 := by
      have h := congrArg Multiset.prod hrest
      rw [Multiset.prod_add, htp, one_mul] at h
      exact h.trans hp
    obtain ⟨B, hBc, hBs, hB⟩ := ih (A - t) hcard hprod
    refine ⟨t ::ₘ B, by simp [hBc], by rw [Multiset.sum_cons, hBs, hrest], ?_⟩
    intro b hb
    rcases Multiset.mem_cons.1 hb with rfl | hb
    · exact ⟨htc, htp⟩
    · exact hB b hb

theorem wishpool_solution : wishpool_target_prop := by
  intro G _ _ H _ m hm
  classical
  have hHpos : 0 < Nat.card H := Nat.card_pos
  constructor
  · rintro ⟨A, hAc, hAp, hAn⟩ hbot
    apply hAn
    have hAp' : (Multiset.map (fun a : H => Abelianization.of (a : G)) A).prod = 1 := by
      simpa [Multiset.fmap_def, Multiset.map_map, Function.comp_def] using hAp
    have hprod : A.prod = 1 := by
      have h1 : Abelianization.of ((A.prod : H) : G) = 1 :=
        (map_multiset_prod (Abelianization.of.comp H.subtype) A).trans hAp'
      have h2 : ((A.prod : H) : G) ∈ commutator G := by
        rw [← Abelianization.ker_of]
        exact h1
      have h3 : ((A.prod : H) : G) ∈ H ⊓ commutator G := ⟨(A.prod).2, h2⟩
      rw [hbot, Subgroup.mem_bot] at h3
      exact Subtype.ext h3
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact wp_partition k A hAc hprod
  · intro hne
    obtain ⟨a, ha⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hne
    have haH : (a : G) ∈ H := (Subgroup.mem_inf.1 a.2).1
    have haC : (a : G) ∈ commutator G := (Subgroup.mem_inf.1 a.2).2
    have hof : Abelianization.of (a : G) = 1 := by
      rw [← MonoidHom.mem_ker, Abelianization.ker_of]
      exact haC
    have hx : (⟨a, haH⟩ : H) ≠ 1 := by
      intro h
      apply ha
      have h' : (a : G) = 1 := congrArg Subtype.val h
      exact Subtype.ext h'
    have hmN : 1 ≤ m * Nat.card H := Nat.mul_le_mul hm hHpos
    refine ⟨(⟨a, haH⟩ : H) ::ₘ Multiset.replicate (m * Nat.card H - 1) 1, ?_, ?_, ?_⟩
    · simp only [Multiset.card_cons, Multiset.card_replicate]
      omega
    · simp [hof]
    · rintro ⟨B, -, hBs, hB⟩
      apply hx
      have hBp : (B.sum).prod = 1 := by
        change (Multiset.join B).prod = 1
        rw [Multiset.prod_join]
        exact Multiset.prod_eq_one fun y hy => by
          obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hy
          exact (hB b hb).2
      rw [hBs] at hBp
      simpa using hBp
