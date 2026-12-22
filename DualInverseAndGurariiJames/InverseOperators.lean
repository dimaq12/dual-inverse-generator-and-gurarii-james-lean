import DualInverseAndGurariiJames.Bases

/-!
# The operators `A` and `A_cc` on a conditional basis, and their inverses

For `y 0 = 1`, `y (k + 1) = y k ^ 2 + 1` and a Schauder basis `b` of a Hilbert space, `A` and `A_cc`
are the bounded operators with `A b_k = (-1 + i y_k)⁻¹ b_k` and `A_cc b_k = (-1 - i y_k)⁻¹ b_k`.
Both generate bounded semigroups. If the basis is conditional, neither inverse, nor any extension of
one of them, generates a strongly continuous semigroup.
-/

namespace DualInverseAndGurariiJames

open Finset Filter Topology

/-! ### The sequence of frequencies -/

/-- The integers `1, 2, 5, 26, 677, …`. -/
def y : ℕ → ℕ
  | 0 => 1
  | k + 1 => y k ^ 2 + 1

theorem one_le_y (k : ℕ) : 1 ≤ y k := by
  cases k <;> simp [y]

theorem two_mul_y_le (k : ℕ) : 2 * y k ≤ y (k + 1) := by
  have : y (k + 1) = y k ^ 2 + 1 := rfl
  zify at *
  nlinarith [sq_nonneg ((y k : ℤ) - 1)]

theorem two_mul_y_le_real (k : ℕ) : 2 * (y k : ℝ) ≤ y (k + 1) := by exact_mod_cast two_mul_y_le k

theorem y_strictMono : StrictMono y :=
  strictMono_nat_of_lt_succ fun k => by have := two_mul_y_le k; have := one_le_y k; omega

/-- The eigenvalues `-1 + i σ y_k` of the inverse; `σ = 1` belongs to `A` and `σ = -1` to
`A_cc`. -/
noncomputable def mu (σ : ℤˣ) (k : ℕ) : ℂ := -1 + Complex.I * ((σ : ℤ) * y k : ℤ)

theorem mu_one (k : ℕ) : mu 1 k = -1 + Complex.I * y k := by simp [mu]

theorem mu_neg_one (k : ℕ) : mu (-1) k = (starRingEnd ℂ) (-1 + Complex.I * y k) := by
  simp [mu]

theorem normSq_mu (σ : ℤˣ) (k : ℕ) : Complex.normSq (mu σ k) = y (k + 1) := by
  rw [Complex.normSq_apply]
  rcases Int.units_eq_one_or σ with h | h <;> subst h <;> simp [mu, y] <;> ring

theorem mu_ne_zero (σ : ℤˣ) (k : ℕ) : mu σ k ≠ 0 := by
  rw [← Complex.normSq_pos, normSq_mu]
  exact_mod_cast one_le_y (k + 1)

theorem norm_mu_sq (σ : ℤˣ) (k : ℕ) : ‖mu σ k‖ ^ 2 = y (k + 1) := by
  rw [← Complex.normSq_eq_norm_sq, normSq_mu]

theorem y_le_norm_mu (σ : ℤˣ) (k : ℕ) : (y k : ℝ) ≤ ‖mu σ k‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_mu_sq]
  simp [y]

theorem re_mu_inv (σ : ℤˣ) (k : ℕ) : ((mu σ k)⁻¹).re = -(1 / (y (k + 1) : ℝ)) := by
  rw [Complex.inv_re, normSq_mu]
  rcases Int.units_eq_one_or σ with h | h <;> subst h <;> simp [mu, neg_div]

/-- The time reflection `exp (t μ̄_k) = exp (2π - 2t) exp ((2π - t) μ_k)`, a consequence of the
integrality of `y k`. -/
theorem exp_time_reflection (σ : ℤˣ) (k : ℕ) (t : ℝ) :
    Complex.exp (t * mu (-σ) k)
      = Complex.exp (2 * Real.pi - 2 * t) * Complex.exp ((2 * Real.pi - t) * mu σ k) := by
  have : (2 * Real.pi - 2 * t : ℂ) + (2 * Real.pi - t) * mu σ k
      = t * mu (-σ) k + ((σ : ℤ) * y k : ℤ) * (2 * Real.pi * Complex.I) := by
    simp only [mu, Units.val_neg]
    push_cast; ring
  rw [← Complex.exp_add, this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ### The variation of the exponentials -/

/-- The exponential is `1`-Lipschitz on the closed left half-plane. -/
theorem norm_exp_sub_exp_le {a c : ℂ} (ha : a.re ≤ 0) (hc : c.re ≤ 0) :
    ‖Complex.exp a - Complex.exp c‖ ≤ ‖a - c‖ := by
  have hconv : Convex ℝ {z : ℂ | z.re ≤ 0} := convex_halfSpace_re_le 0
  have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Complex.exp)
    (f' := Complex.exp) (C := 1) (fun z _ => (Complex.hasDerivAt_exp z).hasDerivWithinAt)
    (fun z hz => by rw [Complex.norm_exp]; exact Real.exp_le_one_iff.2 hz)
    (show c ∈ {z : ℂ | z.re ≤ 0} from hc) (show a ∈ {z : ℂ | z.re ≤ 0} from ha)
  simpa using h

/-- The difference of consecutive exponentials. -/
noncomputable def step (σ : ℤˣ) (t : ℝ) (k : ℕ) : ℝ :=
  ‖Complex.exp (t * (mu σ (k + 1))⁻¹) - Complex.exp (t * (mu σ k)⁻¹)‖

theorem re_mul_mu_inv_nonpos (σ : ℤˣ) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    ((t : ℂ) * (mu σ k)⁻¹).re ≤ 0 := by
  rw [Complex.re_ofReal_mul, re_mu_inv]
  have : (0 : ℝ) ≤ 1 / y (k + 1) := by positivity
  nlinarith

theorem norm_exp_mu_inv_le_one (σ : ℤˣ) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    ‖Complex.exp (t * (mu σ k)⁻¹)‖ ≤ 1 := by
  rw [Complex.norm_exp]
  exact Real.exp_le_one_iff.2 (re_mul_mu_inv_nonpos σ ht k)

theorem norm_exp_mu_inv_le (σ : ℤˣ) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    ‖Complex.exp (t * (mu σ k)⁻¹)‖ ≤ y (k + 1) / t := by
  have hy : (0 : ℝ) < y (k + 1) := by exact_mod_cast one_le_y (k + 1)
  have e : ((t : ℂ) * (mu σ k)⁻¹).re = -(t / y (k + 1)) := by
    rw [Complex.re_ofReal_mul, re_mu_inv]; ring
  have h : (Real.exp (t / y (k + 1)))⁻¹ ≤ (t / (y (k + 1) : ℝ))⁻¹ :=
    inv_anti₀ (by positivity) ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  rwa [Complex.norm_exp, e, Real.exp_neg, ← inv_div t]

theorem step_le_two (σ : ℤˣ) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) : step σ t k ≤ 2 := by
  have h1 := norm_exp_mu_inv_le_one σ ht k
  have h2 := norm_exp_mu_inv_le_one σ ht (k + 1)
  refine (norm_sub_le _ _).trans ?_
  linarith

theorem step_le_head (σ : ℤˣ) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    step σ t k ≤ 2 * y (k + 2) / t := by
  have h1 := norm_exp_mu_inv_le σ ht k
  have h2 := norm_exp_mu_inv_le σ ht (k + 1)
  have h3 : (y (k + 1) : ℝ) / t ≤ y (k + 2) / t := by
    gcongr
    exact y_strictMono.monotone (Nat.le_succ _)
  refine (norm_sub_le _ _).trans ?_
  calc _ ≤ (y (k + 2) : ℝ) / t + y (k + 2) / t := add_le_add h2 (h1.trans h3)
    _ = _ := by ring

theorem step_le_tail (σ : ℤˣ) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) : step σ t k ≤ t / y k := by
  have hy : (0 : ℝ) < y k := by exact_mod_cast one_le_y k
  have hy1 : (0 : ℝ) < y (k + 1) := by exact_mod_cast one_le_y (k + 1)
  refine (norm_exp_sub_exp_le (re_mul_mu_inv_nonpos σ ht _)
    (re_mul_mu_inv_nonpos σ ht _)).trans ?_
  have e : (t : ℂ) * (mu σ (k + 1))⁻¹ - t * (mu σ k)⁻¹
      = t * ((mu σ k - mu σ (k + 1)) * ((mu σ k)⁻¹ * (mu σ (k + 1))⁻¹)) := by
    have := mu_ne_zero σ k
    have := mu_ne_zero σ (k + 1)
    field_simp
  have d : mu σ k - mu σ (k + 1) = Complex.I * ((σ : ℤ) : ℂ) * (((y k : ℝ) - y (k + 1) : ℝ) : ℂ) := by
    simp only [mu]; push_cast; ring
  have hσ : ‖(((σ : ℤ) : ℂ))‖ = 1 := by
    rcases Int.units_eq_one_or σ with h | h <;> subst h <;> simp
  have hd : ‖mu σ k - mu σ (k + 1)‖ ≤ y (k + 1) := by
    rw [d, norm_mul, norm_mul, Complex.norm_I, hσ, Complex.norm_real, Real.norm_eq_abs, one_mul,
      one_mul, abs_le]
    have h2 := two_mul_y_le_real k
    constructor <;> linarith
  rw [e, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg ht, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ ht
  calc ‖mu σ k - mu σ (k + 1)‖ * (‖mu σ k‖⁻¹ * ‖mu σ (k + 1)‖⁻¹)
      ≤ y (k + 1) * ((y k : ℝ)⁻¹ * (y (k + 1) : ℝ)⁻¹) := by
        gcongr
        · exact y_le_norm_mu σ k
        · exact y_le_norm_mu σ (k + 1)
    _ = (y k : ℝ)⁻¹ := by field_simp

theorem sum_step_head (σ : ℤˣ) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ∑ k ∈ range n, step σ t k ≤ 4 * y (n + 1) / t := by
  induction n with
  | zero => simp only [range_zero, sum_empty]; positivity
  | succ n ih =>
    rw [sum_range_succ]
    refine (add_le_add ih (step_le_head σ ht n)).trans ?_
    rw [← add_div]
    gcongr
    linarith [two_mul_y_le_real (n + 1)]

theorem sum_step_tail (σ : ℤˣ) {t : ℝ} (ht : 0 ≤ t) (m n : ℕ) :
    ∑ k ∈ range n, step σ t (m + k) ≤ 2 * t / y m := by
  have hy : ∀ k, (0 : ℝ) < y k := fun k => by exact_mod_cast one_le_y k
  have key : ∑ k ∈ range n, step σ t (m + k) ≤ 2 * t / y m - 2 * t / y (m + n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have h1 := step_le_tail σ ht (m + n)
      have h2 : 2 * t / y (m + (n + 1)) ≤ t / y (m + n) := by
        rw [div_le_div_iff₀ (hy _) (hy _)]
        have h4 : 2 * (y (m + n) : ℝ) ≤ y (m + (n + 1)) := two_mul_y_le_real (m + n)
        have h5 := mul_le_mul_of_nonneg_left h4 ht
        linarith
      have h3 : 2 * t / y (m + n) = t / y (m + n) + t / y (m + n) := by ring
      linarith
  have : 0 ≤ 2 * t / y (m + n) := div_nonneg (by positivity) (hy _).le
  linarith

/-- The exponentials `exp (t / μ_k)` have total variation at most `10`, uniformly in `t ≥ 0`. -/
theorem variation_le (σ : ℤˣ) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ∑ k ∈ range n, step σ t k ≤ 10 := by
  have h0 : ∀ k, 0 ≤ step σ t k := fun k => norm_nonneg _
  have hex : ∃ K, t ≤ y K := by
    obtain ⟨m, hm⟩ := exists_nat_ge t
    exact ⟨m, hm.trans (by exact_mod_cast y_strictMono.id_le m)⟩
  classical
  let K := Nat.find hex
  have hK : t ≤ y K := Nat.find_spec hex
  have hyK : (0 : ℝ) < y K := by exact_mod_cast one_le_y K
  have hle : ∑ k ∈ range n, step σ t k ≤ ∑ k ∈ range (K + n), step σ t k :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun k _ _ => h0 k
  rw [sum_range_add] at hle
  have htail : ∑ k ∈ range n, step σ t (K + k) ≤ 2 := by
    refine (sum_step_tail σ ht K n).trans ?_
    rw [div_le_iff₀ hyK]
    linarith
  have hhead : ∑ k ∈ range K, step σ t k ≤ 8 := by
    rcases Nat.lt_or_ge K 2 with hK2 | hK2
    · refine (sum_le_sum fun k _ => step_le_two σ ht k).trans ?_
      rw [sum_const, card_range, nsmul_eq_mul]
      have : (K : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hK2
      linarith
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hK2
      have hlt : (y (m + 1) : ℝ) < t := not_le.1 (Nat.find_min hex (show m + 1 < K by omega))
      have htp : 0 < t := lt_of_le_of_lt (Nat.cast_nonneg _) hlt
      rw [hm, sum_range_succ, sum_range_succ]
      have h1 := sum_step_head σ htp m
      have h2 : 4 * (y (m + 1) : ℝ) / t ≤ 4 := by
        rw [div_le_iff₀ htp]; linarith
      linarith [step_le_two σ ht m, step_le_two σ ht (m + 1)]
  linarith

theorem tendsto_mu_inv (σ : ℤˣ) : Tendsto (fun k => (mu σ k)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g := fun k : ℕ => ((k : ℝ))⁻¹) (Eventually.of_forall fun _ => norm_nonneg _)
    ?_ tendsto_inv_atTop_nhds_zero_nat
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [norm_inv]
  refine inv_anti₀ (by exact_mod_cast hk) (le_trans ?_ (y_le_norm_mu σ k))
  exact_mod_cast y_strictMono.id_le k

theorem norm_mu_inv_sub_le (σ : ℤˣ) (k : ℕ) :
    ‖(mu σ (k + 1))⁻¹ - (mu σ k)⁻¹‖ ≤ 2 * (1 / 2) ^ k := by
  have hy : ∀ k : ℕ, (2 : ℝ) ^ k ≤ y k := by
    intro k
    induction k with
    | zero => simp [y]
    | succ k ih => rw [pow_succ]; linarith [two_mul_y_le_real k]
  have hb : ∀ k, ‖(mu σ k)⁻¹‖ ≤ (1 / 2 : ℝ) ^ k := fun k => by
    rw [norm_inv, one_div, inv_pow]
    exact inv_anti₀ (by positivity) ((hy k).trans (y_le_norm_mu σ k))
  refine (norm_sub_le _ _).trans ?_
  have h1 := hb (k + 1)
  have h2 := hb k
  have h3 : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2) ^ k := by
    rw [pow_succ]; linarith [show (0 : ℝ) ≤ (1 / 2) ^ k by positivity]
  linarith

/-! ### The operators -/

section Operators

variable {X : Type*} [NormedAddCommGroup X]

/-- The bounded operator with `b k ↦ (-1 + i σ y_k)⁻¹ • b k`: the operator `A` for `σ = 1`, and
`A_cc` for `σ = -1`. -/
noncomputable def diagOp [NormedSpace ℂ X] [CompleteSpace X] (b : SchauderBasis ℂ X) (σ : ℤˣ) :
    X →L[ℂ] X := multiplier b (fun k => (mu σ k)⁻¹) 0

theorem diagOp_basis [NormedSpace ℂ X] [CompleteSpace X] (b : SchauderBasis ℂ X) (σ : ℤˣ)
    (k : ℕ) : diagOp b σ (b k) = (mu σ k)⁻¹ • b k := by
  obtain ⟨K, hK⟩ := b.exists_norm_proj_le
  refine multiplier_basis hK ?_ (tendsto_mu_inv σ) k
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_mu_inv_sub_le σ)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2)

/-- The semigroup generated by `A` or `A_cc` is bounded by `1 + 10 K`, where `K` bounds the partial
sum projections of the basis. -/
theorem norm_exp_diagOp_le [NormedSpace ℂ X] [CompleteSpace X] (b : SchauderBasis ℂ X) {K : ℝ}
    (hK : ∀ n, ‖b.proj n‖ ≤ K) (σ : ℤˣ) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp ((t : ℂ) • diagOp b σ)‖ ≤ 1 + 10 * K := by
  have hV := variation_le σ ht
  have hc : Summable fun k => ‖Complex.exp (t * (mu σ (k + 1))⁻¹) - Complex.exp (t * (mu σ k)⁻¹)‖ :=
    summable_of_sum_range_le (fun _ => norm_nonneg _) hV
  have hl : Tendsto (fun k => Complex.exp (t * (mu σ k)⁻¹)) atTop (𝓝 1) := by
    have h := (Complex.continuous_exp.tendsto _).comp ((tendsto_mu_inv σ).const_mul (t : ℂ))
    simpa [Function.comp_def] using h
  have e : NormedSpace.exp ((t : ℂ) • diagOp b σ)
      = multiplier b (fun k => Complex.exp (t * (mu σ k)⁻¹)) 1 := by
    refine ext_basis b fun k => ?_
    rw [multiplier_basis hK hc hl]
    exact exp_apply_eigenvector (by rw [smul_apply, diagOp_basis, smul_smul])
  rw [e]
  refine (norm_multiplier_le hK hV).trans (le_of_eq ?_)
  rw [norm_one, mul_comm]

/-- **Neither inverse generates.** For a conditional Schauder basis of a Hilbert space, no strongly
continuous semigroup has a generator that extends `A⁻¹` (`σ = 1`) or `A_cc⁻¹` (`σ = -1`). -/
theorem inverse_not_generator [InnerProductSpace ℂ X] [CompleteSpace X] (b : SchauderBasis ℂ X)
    (hb : ¬ IsUnconditional b) (σ : ℤˣ) :
    ¬ ∃ S : ℝ → X →L[ℂ] X, IsC0Semigroup S ∧ inverseGraph (diagOp b σ) ⊆ generatorGraph S := by
  rintro ⟨S, hS, hgen⟩
  refine hb (isUnconditional_of_semigroup b hS (a := -1) (n := fun k => (σ : ℤ) * y k) ?_ ?_)
  · intro j k h
    have h' : (y j : ℤ) = y k := mul_left_cancel₀ σ.ne_zero h
    exact y_strictMono.injective (by exact_mod_cast h')
  · intro k
    refine hgen ?_
    change diagOp b σ (mu σ k • b k) = b k
    rw [map_smul, diagOp_basis, smul_smul, mul_inv_cancel₀ (mu_ne_zero σ k), one_smul]

/-- For a conditional basis the operators `b k ↦ exp (t μ_k) b k` are not uniformly bounded on any
interval `(0, t₀)`. -/
theorem candidate_not_locally_bounded [InnerProductSpace ℂ X] [CompleteSpace X]
    (b : SchauderBasis ℂ X) (hb : ¬ IsUnconditional b) (σ : ℤˣ) {t₀ : ℝ} (ht₀ : 0 < t₀) (C : ℝ) :
    ¬ ∀ t ∈ Set.Ioo 0 t₀, ∀ (s : Finset ℕ) (α : ℕ → ℂ),
      ‖∑ k ∈ s, Complex.exp (t * mu σ k) • α k • b k‖ ≤ C * ‖∑ k ∈ s, α k • b k‖ := by
  intro h
  apply hb
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * Real.pi / t₀)
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  have hC0 : 0 ≤ max C 1 := le_trans zero_le_one (le_max_right _ _)
  -- powers of the bound on a short interval
  have pow : ∀ t ∈ Set.Ioo 0 t₀, ∀ (j : ℕ) (s : Finset ℕ) (α : ℕ → ℂ),
      ‖∑ k ∈ s, Complex.exp ((j * t : ℝ) * mu σ k) • α k • b k‖
        ≤ max C 1 ^ j * ‖∑ k ∈ s, α k • b k‖ := by
    intro t ht j
    induction j with
    | zero => intro s α; simp
    | succ j ih =>
      intro s α
      have h1 := h t ht s fun k => Complex.exp ((j * t : ℝ) * mu σ k) * α k
      have h2 := ih s α
      simp only [mul_smul] at h1
      have e : ∀ k, Complex.exp (((j + 1 : ℕ) * t : ℝ) * mu σ k) • α k • b k
          = Complex.exp (t * mu σ k) • Complex.exp ((j * t : ℝ) * mu σ k) • α k • b k := by
        intro k
        rw [smul_smul (Complex.exp (t * mu σ k)), ← Complex.exp_add]
        congr 2; push_cast; ring
      simp only [e]
      calc _ ≤ C * ‖∑ k ∈ s, Complex.exp ((j * t : ℝ) * mu σ k) • α k • b k‖ := h1
        _ ≤ max C 1 * (max C 1 ^ j * ‖∑ k ∈ s, α k • b k‖) :=
            mul_le_mul (le_max_left _ _) h2 (norm_nonneg _) hC0
        _ = _ := by rw [pow_succ]; ring
  have full : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ (s : Finset ℕ) (α : ℕ → ℂ),
      ‖∑ k ∈ s, Complex.exp (t * mu σ k) • α k • b k‖
        ≤ max C 1 ^ m * ‖∑ k ∈ s, α k • b k‖ := by
    intro t ht s α
    rcases ht.1.eq_or_lt with h0 | h0
    · subst h0
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (le_max_right _ _))
    · have h1 := pow (t / m) ⟨by positivity, ?_⟩ m s α
      · rwa [mul_div_cancel₀ t hm0.ne'] at h1
      · rw [div_lt_iff₀ hm0]
        rw [div_lt_iff₀ ht₀] at hm
        linarith [ht.2]
  have split : ∀ (t : ℝ) (k : ℕ), Complex.exp (Complex.I * (((σ : ℤ) * y k : ℤ) : ℂ) * t)
      = Complex.exp t * Complex.exp (t * mu σ k) := by
    intro t k
    rw [← Complex.exp_add]; congr 1; simp only [mu]; ring
  have hinj : Function.Injective fun k => (σ : ℤ) * (y k : ℤ) := by
    intro j k h
    have h' : (y j : ℤ) = y k := mul_left_cancel₀ σ.ne_zero h
    exact y_strictMono.injective (by exact_mod_cast h')
  have orbit : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ (s : Finset ℕ) (α : ℕ → ℂ),
      ‖∑ k ∈ s, Complex.exp (Complex.I * (((σ : ℤ) * y k : ℤ) : ℂ) * t) • α k • b k‖
        ≤ (Real.exp (2 * Real.pi) * max C 1 ^ m) * ‖∑ k ∈ s, α k • b k‖ := by
    intro t ht s α
    simp only [split, mul_smul]
    rw [← smul_sum, norm_smul, Complex.norm_exp, Complex.ofReal_re, mul_assoc]
    exact mul_le_mul (Real.exp_le_exp.2 ht.2) (full t ht s α) (norm_nonneg _) (Real.exp_pos _).le
  refine isUnconditional_of_estimates b (C := (Real.exp (2 * Real.pi) * max C 1 ^ m) ^ 2)
    fun s α => ⟨?_, ?_⟩
  · exact sum_sq_le_of_orbit s _ hinj.injOn _ fun t ht => orbit t ht s α
  · refine le_sum_sq_of_orbit s _ hinj.injOn _ fun t ht => ?_
    have h1 := orbit (2 * Real.pi - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ s
      fun k => Complex.exp (Complex.I * (((σ : ℤ) * y k : ℤ) : ℂ) * t) * α k
    have e : ∀ k, Complex.exp (Complex.I * (((σ : ℤ) * y k : ℤ) : ℂ) * ((2 * Real.pi - t : ℝ) : ℂ)) •
        (Complex.exp (Complex.I * (((σ : ℤ) * y k : ℤ) : ℂ) * t) * α k) • b k = α k • b k := by
      intro k
      rw [mul_smul, smul_smul, ← Complex.exp_add]
      have : Complex.I * (((σ : ℤ) * y k : ℤ) : ℂ) * ((2 * Real.pi - t : ℝ) : ℂ)
          + Complex.I * (((σ : ℤ) * y k : ℤ) : ℂ) * t
          = ((σ : ℤ) * y k : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I, one_smul]
    simp only [e] at h1
    simpa only [mul_smul] using h1

/-- **The operators `A` and `A_cc` on a conditional basis.** Let `b` be a conditional Schauder basis
of a Hilbert space. There are bounded injective operators `A` and `A_cc` with dense range, diagonal
with respect to `b` with eigenvalues `(-1 + i y_k)⁻¹` and their conjugates, which generate bounded
semigroups, while no strongly continuous semigroup has `A⁻¹` or `A_cc⁻¹`, or an extension of one
of them, as its generator. -/
theorem both_inverses_fail [InnerProductSpace ℂ X] [CompleteSpace X] (b : SchauderBasis ℂ X)
    (hb : ¬ IsUnconditional b) :
    ∃ A Acc : X →L[ℂ] X,
      (∀ k, A (b k) = (-1 + Complex.I * y k)⁻¹ • b k) ∧
      (∀ k, Acc (b k) = (starRingEnd ℂ) (-1 + Complex.I * y k)⁻¹ • b k) ∧
      (Function.Injective A ∧ DenseRange A) ∧ (Function.Injective Acc ∧ DenseRange Acc) ∧
      (∃ C, ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp ((t : ℂ) • A)‖ ≤ C ∧
        ‖NormedSpace.exp ((t : ℂ) • Acc)‖ ≤ C) ∧
      (¬ ∃ S : ℝ → X →L[ℂ] X, IsC0Semigroup S ∧ inverseGraph A ⊆ generatorGraph S) ∧
      ¬ ∃ S : ℝ → X →L[ℂ] X, IsC0Semigroup S ∧ inverseGraph Acc ⊆ generatorGraph S := by
  obtain ⟨K, hK⟩ := b.exists_norm_proj_le
  have hne : ∀ σ k, (mu σ k)⁻¹ ≠ 0 := fun σ k => inv_ne_zero (mu_ne_zero σ k)
  refine ⟨diagOp b 1, diagOp b (-1), fun k => ?_, fun k => ?_,
    ⟨injective_diagonal b (diagOp_basis b 1) (hne 1),
      denseRange_diagonal b (diagOp_basis b 1) (hne 1)⟩,
    ⟨injective_diagonal b (diagOp_basis b (-1)) (hne (-1)),
      denseRange_diagonal b (diagOp_basis b (-1)) (hne (-1))⟩,
    ⟨1 + 10 * K, fun t ht => ⟨norm_exp_diagOp_le b hK 1 ht, norm_exp_diagOp_le b hK (-1) ht⟩⟩,
    inverse_not_generator b hb 1, inverse_not_generator b hb (-1)⟩
  · rw [diagOp_basis, mu_one]
  · rw [diagOp_basis, mu_neg_one, map_inv₀]

end Operators

end DualInverseAndGurariiJames
