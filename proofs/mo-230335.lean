import OMAStatements.S_mo_230335

-- Problem: Bit complexity versus arithmetic complexity of polynomial multiplication
-- Upstream: formal-conjectures statements/mo-230335.lean:0 (declaration OMA.S_mo_230335.main)
-- Credit: @wjc1207 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Polynomial Finset

theorem OMA.solution : type_of% @OMA.S_mo_230335.main := by
  intro P Q A B m hA hB hP hQ
  rw [coeff_mul]
  have h1 :
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, |P.coeff x.1 * Q.coeff x.2| ≤
        ∑ _x ∈ Finset.HasAntidiagonal.antidiagonal m, A * B := by
    refine sum_le_sum fun x _ => ?_
    rw [abs_mul]
    exact mul_le_mul (hP x.1) (hQ x.2) (abs_nonneg _) hA
  have h2 :
      ∑ _x ∈ Finset.HasAntidiagonal.antidiagonal m, A * B = ((m + 1 : ℕ) : ℤ) * A * B := by
    rw [sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, mul_assoc]
  exact (abs_sum_le_sum_abs _ _).trans (h1.trans_eq h2)
