import DualInverseAndGurariiJames.Semigroups

/-!
# Orbits with integer frequencies and Parseval's identity

If the frequencies `n k` are distinct integers, the trigonometric polynomial
`t ↦ ∑ exp (i n_k t) v_k` with values in a Hilbert space satisfies Parseval's identity over one
period. A semigroup whose generator has the eigenvalues `a + i n_k` therefore forces its
eigenvectors to satisfy two-sided `ℓ²` estimates.
-/

namespace DualInverseAndGurariiJames

open Finset MeasureTheory intervalIntegral
open scoped InnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {ι : Type*}

/-- The integral of `exp (i m t)` over a period. -/
theorem integral_exp_int (m : ℤ) :
    ∫ t in (0 : ℝ)..2 * Real.pi, Complex.exp (Complex.I * m * t)
      = if m = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp
  · have hc : Complex.I * (m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast h)
    rw [integral_exp_mul_complex hc]
    have : Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = m * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp

theorem inner_self_cast (x : X) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

/-- The square of the norm of a trigonometric polynomial with integer frequencies. -/
theorem normSq_trigPoly (s : Finset ι) (n : ι → ℤ) (v : ι → X) (t : ℝ) :
    ((‖∑ k ∈ s, Complex.exp (Complex.I * n k * t) • v k‖ ^ 2 : ℝ) : ℂ)
      = ∑ j ∈ s, ∑ k ∈ s, Complex.exp (Complex.I * ((n k - n j : ℤ) : ℂ) * t) * ⟪v j, v k⟫_ℂ := by
  rw [← inner_self_cast, sum_inner]
  refine sum_congr rfl fun j _ => ?_
  rw [inner_sum]
  refine sum_congr rfl fun k _ => ?_
  have e : (starRingEnd ℂ) (Complex.exp (Complex.I * n j * t)) * Complex.exp (Complex.I * n k * t)
      = Complex.exp (Complex.I * ((n k - n j : ℤ) : ℂ) * t) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast]
    push_cast
    ring
  rw [inner_smul_left, inner_smul_right, ← mul_assoc, e]

theorem intervalIntegrable_exp_mul (m : ℤ) (c : ℂ) : IntervalIntegrable
    (fun t : ℝ => Complex.exp (Complex.I * m * t) * c) volume 0 (2 * Real.pi) :=
  Continuous.intervalIntegrable (by fun_prop) _ _

/-- The integral of one row of the expansion. -/
theorem integral_row (s : Finset ι) (n : ι → ℤ) (hn : Set.InjOn n s) (v : ι → X) {j : ι}
    (hj : j ∈ s) : ∫ t in (0 : ℝ)..2 * Real.pi,
      ∑ k ∈ s, Complex.exp (Complex.I * ((n k - n j : ℤ) : ℂ) * t) * ⟪v j, v k⟫_ℂ
        = ((2 * Real.pi : ℝ) : ℂ) * ((‖v j‖ ^ 2 : ℝ) : ℂ) := by
  rw [intervalIntegral.integral_finsetSum fun k _ => intervalIntegrable_exp_mul (n k - n j) _]
  rw [sum_eq_single_of_mem j hj]
  · rw [intervalIntegral.integral_mul_const, integral_exp_int, ite_eq_left (sub_self _),
      inner_self_cast]
  · intro k hk hkj
    rw [intervalIntegral.integral_mul_const, integral_exp_int, ite_eq_right, zero_mul]
    exact fun h => hkj (hn hk hj (sub_eq_zero.1 h))

/-- Parseval's identity for trigonometric polynomials with values in a Hilbert space. -/
theorem parseval (s : Finset ι) (n : ι → ℤ) (hn : Set.InjOn n s) (v : ι → X) :
    ∫ t in (0 : ℝ)..2 * Real.pi, ‖∑ k ∈ s, Complex.exp (Complex.I * n k * t) • v k‖ ^ 2
      = 2 * Real.pi * ∑ k ∈ s, ‖v k‖ ^ 2 := by
  have hi : ∀ j ∈ s, IntervalIntegrable (fun t : ℝ =>
      ∑ k ∈ s, Complex.exp (Complex.I * ((n k - n j : ℤ) : ℂ) * t) * ⟪v j, v k⟫_ℂ)
      volume 0 (2 * Real.pi) := fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _
  have h1 : ((∫ t in (0 : ℝ)..2 * Real.pi,
      ‖∑ k ∈ s, Complex.exp (Complex.I * n k * t) • v k‖ ^ 2 : ℝ) : ℂ)
      = ∫ t in (0 : ℝ)..2 * Real.pi, ∑ j ∈ s, ∑ k ∈ s,
        Complex.exp (Complex.I * ((n k - n j : ℤ) : ℂ) * t) * ⟪v j, v k⟫_ℂ := by
    rw [← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun t _ => normSq_trigPoly s n v t
  have h2 : ((∫ t in (0 : ℝ)..2 * Real.pi,
      ‖∑ k ∈ s, Complex.exp (Complex.I * n k * t) • v k‖ ^ 2 : ℝ) : ℂ)
      = ((2 * Real.pi * ∑ k ∈ s, ‖v k‖ ^ 2 : ℝ) : ℂ) := by
    rw [h1, intervalIntegral.integral_finsetSum hi, sum_congr rfl fun j hj => integral_row s n hn v hj,
      ← mul_sum]
    simp only [Complex.ofReal_mul, Complex.ofReal_sum]
  exact Complex.ofReal_injective h2

/-- If the orbit of `∑ v_k` over one period is bounded by `M ‖∑ v_k‖`, then
`∑ ‖v_k‖² ≤ M² ‖∑ v_k‖²`. -/
theorem sum_sq_le_of_orbit (s : Finset ι) (n : ι → ℤ) (hn : Set.InjOn n s) (v : ι → X) {M : ℝ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖∑ k ∈ s, Complex.exp (Complex.I * n k * t) • v k‖ ≤ M * ‖∑ k ∈ s, v k‖) :
    ∑ k ∈ s, ‖v k‖ ^ 2 ≤ M ^ 2 * ‖∑ k ∈ s, v k‖ ^ 2 := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hi := intervalIntegral.integral_mono_on hp.le
    (f := fun t : ℝ => ‖∑ k ∈ s, Complex.exp (Complex.I * n k * t) • v k‖ ^ 2)
    (g := fun _ => (M * ‖∑ k ∈ s, v k‖) ^ 2) (μ := volume)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (by simp)
    (fun t ht => pow_le_pow_left₀ (norm_nonneg _) (h t ht) 2)
  rw [parseval s n hn v, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_pow] at hi
  exact le_of_mul_le_mul_left hi hp

/-- If `‖∑ v_k‖` is bounded by `M` times the norm of every point of the orbit over one period, then
`‖∑ v_k‖² ≤ M² ∑ ‖v_k‖²`. -/
theorem le_sum_sq_of_orbit (s : Finset ι) (n : ι → ℤ) (hn : Set.InjOn n s) (v : ι → X) {M : ℝ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖∑ k ∈ s, v k‖ ≤ M * ‖∑ k ∈ s, Complex.exp (Complex.I * n k * t) • v k‖) :
    ‖∑ k ∈ s, v k‖ ^ 2 ≤ M ^ 2 * ∑ k ∈ s, ‖v k‖ ^ 2 := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hi := intervalIntegral.integral_mono_on hp.le
    (f := fun _ => ‖∑ k ∈ s, v k‖ ^ 2) (μ := volume)
    (g := fun t : ℝ => M ^ 2 * ‖∑ k ∈ s, Complex.exp (Complex.I * n k * t) • v k‖ ^ 2)
    (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun t ht => by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h t ht) 2)
  rw [intervalIntegral.integral_const_mul, parseval s n hn v, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero] at hi
  refine le_of_mul_le_mul_left (hi.trans (le_of_eq ?_)) hp
  ring

/-- **Two-sided `ℓ²` estimates.** Let `S` be a strongly continuous semigroup on a Hilbert space whose
generator has the eigenpairs `(φ k, a + i n_k)` with distinct integers `n_k`. If
`‖exp (-a t) S(t)‖ ≤ M` on `[0, 2π]`, then the eigenvectors satisfy both `ℓ²` estimates with the
constant `M²`. -/
theorem riesz_estimates {S : ℝ → X →L[ℂ] X} (hS : IsC0Semigroup S) {φ : ι → X} {a : ℂ}
    {n : ι → ℤ} (hn : Function.Injective n)
    (hgen : ∀ k, (φ k, (a + Complex.I * n k) • φ k) ∈ generatorGraph S) {M : ℝ}
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖Complex.exp (-(t * a)) • S t‖ ≤ M)
    (s : Finset ι) (α : ι → ℂ) :
    ∑ k ∈ s, ‖α k • φ k‖ ^ 2 ≤ M ^ 2 * ‖∑ k ∈ s, α k • φ k‖ ^ 2 ∧
      ‖∑ k ∈ s, α k • φ k‖ ^ 2 ≤ M ^ 2 * ∑ k ∈ s, ‖α k • φ k‖ ^ 2 := by
  have act : ∀ t : ℝ, 0 ≤ t → ∀ k, ∀ c : ℂ, (Complex.exp (-(t * a)) • S t) (c • φ k)
      = Complex.exp (Complex.I * n k * t) • c • φ k := by
    intro t ht k c
    rw [smul_apply, map_smul, semigroup_eigenvector hS (hgen k) ht,
      smul_comm c, smul_smul, ← Complex.exp_add]
    congr 2; ring
  constructor
  · refine sum_sq_le_of_orbit s n hn.injOn _ fun t ht => ?_
    have h1 := (Complex.exp (-(t * a)) • S t).le_of_opNorm_le (hM t ht) (∑ k ∈ s, α k • φ k)
    rwa [map_sum, sum_congr rfl fun k _ => act t ht.1 k (α k)] at h1
  · refine le_sum_sq_of_orbit s n hn.injOn _ fun t ht => ?_
    have ht' : 2 * Real.pi - t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h1 := (Complex.exp (-((2 * Real.pi - t : ℝ) * a)) • S (2 * Real.pi - t)).le_of_opNorm_le
      (hM _ ht') (∑ k ∈ s, Complex.exp (Complex.I * n k * t) • α k • φ k)
    have e : (Complex.exp (-((2 * Real.pi - t : ℝ) * a)) • S (2 * Real.pi - t))
        (∑ k ∈ s, Complex.exp (Complex.I * n k * t) • α k • φ k) = ∑ k ∈ s, α k • φ k := by
      rw [map_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [smul_smul, act _ ht'.1, ← smul_smul, smul_smul, ← Complex.exp_add]
      have : Complex.I * (n k : ℂ) * ((2 * Real.pi - t : ℝ) : ℂ) + Complex.I * n k * t
          = n k * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I, one_smul]
    rwa [e] at h1

end DualInverseAndGurariiJames
