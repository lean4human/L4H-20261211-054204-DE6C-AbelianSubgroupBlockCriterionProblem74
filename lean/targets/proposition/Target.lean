import Mathlib

universe u

open scoped IsMulCommutative

/-- Proposition 7 (answers Aliabadi's Problem 7.4): for a finite group `G`, an abelian
subgroup `H`, and `m ≥ 1`, there is a multiset `A` supported in `H` of size `m|H|` with
`∏_{a∈A} π(a) = 1` that cannot be partitioned into `m` blocks of size `|H|`, each of
product `1`, iff `H ∩ [G,G] ≠ {1}`.  Multisets supported in `H` are encoded as
multisets of `↥H`; block products are taken in the commutative group `↥H`. -/
def wishpool_target_prop : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] (H : Subgroup G) [IsMulCommutative H] (m : ℕ),
    1 ≤ m →
    ((∃ A : Multiset H,
        Multiset.card A = m * Nat.card H ∧
        (A.map (fun a => Abelianization.of (a : G))).prod = 1 ∧
        ¬ ∃ B : Multiset (Multiset H),
            Multiset.card B = m ∧ B.sum = A ∧
            ∀ b ∈ B, Multiset.card b = Nat.card H ∧ b.prod = 1) ↔
      H ⊓ commutator G ≠ ⊥)
