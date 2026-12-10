import Mathlib

abbrev VegaCosoSkeletonSum := AddMonoidAlgebra ℕ ℝ

def vegaCosoSymmetric (p : VegaCosoSkeletonSum) : Prop := ∀ t, p.coeff (-t) = p.coeff t

noncomputable def vegaCosoAugmentation : VegaCosoSkeletonSum →+* ℕ := (AddMonoidAlgebra.lift ℕ ℕ ℝ 1).toRingHom

noncomputable def vegaCosoFixedOne : Submonoid VegaCosoSkeletonSum where
  carrier := {p | vegaCosoSymmetric p ∧ Odd (vegaCosoAugmentation p)}
  one_mem' := by
    refine ⟨fun t => ?_, by simp⟩
    rw [AddMonoidAlgebra.one_def]
    simp [Finsupp.single_apply, eq_comm]
  mul_mem' := by
    rintro p q ⟨hp, hpo⟩ ⟨hq, hqo⟩
    refine ⟨fun t => ?_, by rw [map_mul]; exact hpo.mul hqo⟩
    rw [AddMonoidAlgebra.coeff_mul_apply_left, AddMonoidAlgebra.coeff_mul_apply_left,
      Finsupp.sum, Finsupp.sum]
    refine Finset.sum_nbij' Neg.neg Neg.neg ?_ ?_ (fun _ _ => neg_neg _)
      (fun _ _ => neg_neg _) ?_
    · intro a ha
      simpa only [Finsupp.mem_support_iff, hp a] using ha
    · intro a ha
      simpa only [Finsupp.mem_support_iff, hp a] using ha
    · intro a _
      rw [hp a, neg_neg, ← neg_add, hq]

/-- A common bound on the ratio of any two positive atomic factorization lengths. -/
def wishpool_target_prop : Prop :=
  ∃ R : ℝ, ∀ (p : ↥vegaCosoFixedOne) (first second : List ↥vegaCosoFixedOne),
    (∀ a ∈ first, Irreducible a) →
    (∀ a ∈ second, Irreducible a) →
    first.prod = p →
    second.prod = p →
    0 < first.length →
    0 < second.length →
    (second.length : ℝ) ≤ (first.length : ℝ) * R
