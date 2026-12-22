import DualInverseAndGurariiJames.Bases

/-!
# Partial multipliers with respect to a Schauder basis of a Hilbert space

If the partial sum projections of a basis of a Hilbert space are bounded by `K`, then consecutive
blocks `u`, `v` satisfy `|⟪u, v⟫| ≤ s ‖u‖ ‖v‖` with `s = √(1 - K⁻²) < 1`. Iterating over dyadic
blocks gives a bound `C N ^ γ` with `γ < 1` for the multipliers on the first `N` basis vectors. This
is a Hilbert space case of the theorem of V. I. Gurarii and N. I. Gurarii and of R. C. James.
-/

namespace DualInverseAndGurariiJames

open Finset Filter Topology
open scoped InnerProductSpace

/-- The number `√(1 - K⁻²)`, the cosine of the smallest possible angle between a subspace and the
kernel of a projection of norm `K` onto it. -/
noncomputable def cosAngle (K : ℝ) : ℝ := √(1 - 1 / K ^ 2)

theorem cosAngle_nonneg (K : ℝ) : 0 ≤ cosAngle K := Real.sqrt_nonneg _

theorem cosAngle_sq {K : ℝ} (hK : 1 ≤ K) : cosAngle K ^ 2 = 1 - 1 / K ^ 2 := by
  refine Real.sq_sqrt ?_
  rw [sub_nonneg, div_le_one (by positivity)]
  exact one_le_pow₀ hK

theorem cosAngle_lt_one {K : ℝ} (hK : 1 ≤ K) : cosAngle K < 1 := by
  have h := cosAngle_sq hK
  have : 0 < 1 / K ^ 2 := by positivity
  nlinarith [cosAngle_nonneg K]

section Angle

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

/-- If `‖u‖ ≤ K ‖u + c v‖` for all scalars `c`, then `|⟪u, v⟫| ≤ √(1 - K⁻²) ‖u‖ ‖v‖`. -/
theorem norm_inner_le {u v : X} {K : ℝ} (hK : 1 ≤ K) (h : ∀ c : ℂ, ‖u‖ ≤ K * ‖u + c • v‖) :
    ‖⟪u, v⟫_ℂ‖ ≤ cosAngle K * (‖u‖ * ‖v‖) := by
  rcases eq_or_ne v 0 with hv | hv
  · subst hv; simp
  have hv0 : 0 < ‖v‖ ^ 2 := by positivity
  set q := ‖⟪u, v⟫_ℂ‖ ^ 2 with hq
  have e : ‖u + (-((starRingEnd ℂ) ⟪u, v⟫_ℂ) / ((‖v‖ ^ 2 : ℝ) : ℂ)) • v‖ ^ 2
      = ‖u‖ ^ 2 - q / ‖v‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, norm_smul, norm_div, norm_neg, RCLike.norm_conj,
      Complex.norm_real, Real.norm_of_nonneg hv0.le]
    have h1 : -((starRingEnd ℂ) ⟪u, v⟫_ℂ) / ((‖v‖ ^ 2 : ℝ) : ℂ) * ⟪u, v⟫_ℂ
        = ((-(q / ‖v‖ ^ 2) : ℝ) : ℂ) := by
      have h2 : (starRingEnd ℂ) ⟪u, v⟫_ℂ * ⟪u, v⟫_ℂ = ((q : ℝ) : ℂ) := by
        rw [hq, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast at h2 ⊢
      rw [neg_div, neg_mul, div_mul_eq_mul_div, h2]
    rw [h1]
    change ‖u‖ ^ 2 + 2 * ((-(q / ‖v‖ ^ 2) : ℝ) : ℂ).re + _ = _
    rw [Complex.ofReal_re, mul_pow, div_pow, ← hq]
    field_simp
    ring
  have h1 := pow_le_pow_left₀ (norm_nonneg _)
    (h (-((starRingEnd ℂ) ⟪u, v⟫_ℂ) / ((‖v‖ ^ 2 : ℝ) : ℂ))) 2
  rw [mul_pow, e] at h1
  refine le_of_sq_le_sq ?_ (by have := cosAngle_nonneg K; positivity)
  rw [mul_pow, mul_pow, cosAngle_sq hK, ← hq]
  have hK2 : 0 < K ^ 2 := by positivity
  have h2 : ‖u‖ ^ 2 * ‖v‖ ^ 2 ≤ K ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2 - q) := by
    calc ‖u‖ ^ 2 * ‖v‖ ^ 2 ≤ K ^ 2 * (‖u‖ ^ 2 - q / ‖v‖ ^ 2) * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 hv0.le
      _ = _ := by field_simp
  have h3 : ‖u‖ ^ 2 * ‖v‖ ^ 2 / K ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 - q := by
    rw [div_le_iff₀ hK2]; linarith
  have h4 : (1 - 1 / K ^ 2) * (‖u‖ ^ 2 * ‖v‖ ^ 2)
      = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ‖u‖ ^ 2 * ‖v‖ ^ 2 / K ^ 2 := by ring
  linarith

/-- The two parallelogram estimates for a pair of vectors at a positive angle. -/
theorem normSq_add_bounds {u v : X} {K : ℝ} (hK : 1 ≤ K) (h : ∀ c : ℂ, ‖u‖ ≤ K * ‖u + c • v‖) :
    (1 - cosAngle K) * (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤ ‖u + v‖ ^ 2 ∧
      ‖u + v‖ ^ 2 ≤ (1 + cosAngle K) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have h1 := norm_inner_le hK h
  have h2 := norm_add_sq (𝕜 := ℂ) u v
  have h3 := abs_le.1 ((RCLike.abs_re_le_norm ⟪u, v⟫_ℂ).trans h1)
  have h4 : cosAngle K * (2 * (‖u‖ * ‖v‖)) ≤ cosAngle K * (‖u‖ ^ 2 + ‖v‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖u‖ - ‖v‖)]) (cosAngle_nonneg K)
  constructor <;> nlinarith [h3.1, h3.2]

end Angle

section Blocks

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

theorem one_le_of_proj_bound (b : SchauderBasis ℂ X) {K : ℝ} (hK : ∀ n, ‖b.proj n‖ ≤ K) :
    1 ≤ K := by
  have h1 := (b.proj 1).le_of_opNorm_le (hK 1) (b 0)
  rw [SchauderBasis.proj_apply_basis_mem, ite_eq_left one_pos] at h1
  have h0 : 0 < ‖b 0‖ := norm_pos_iff.2 (b.linearIndependent.ne_zero 0)
  exact le_of_mul_le_mul_right (by linarith) h0

/-- Two consecutive blocks are at a positive angle. -/
theorem norm_block_le (b : SchauderBasis ℂ X) {K : ℝ} (hK : ∀ n, ‖b.proj n‖ ≤ K) (α : ℕ → ℂ)
    (a m n : ℕ) (c : ℂ) : ‖∑ k ∈ Ico a m, α k • b k‖
      ≤ K * ‖∑ k ∈ Ico a m, α k • b k + c • ∑ k ∈ Ico m n, α k • b k‖ := by
  have h1 := (b.proj m).le_of_opNorm_le (hK m)
    (∑ k ∈ Ico a m, α k • b k + c • ∑ k ∈ Ico m n, α k • b k)
  have e1 : b.proj m (∑ k ∈ Ico a m, α k • b k) = ∑ k ∈ Ico a m, α k • b k := by
    rw [map_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [map_smul, SchauderBasis.proj_apply_basis_mem, ite_eq_left (mem_Ico.1 hk).2]
  have e2 : b.proj m (∑ k ∈ Ico m n, α k • b k) = 0 := by
    rw [map_sum]
    refine sum_eq_zero fun k hk => ?_
    rw [map_smul, SchauderBasis.proj_apply_basis_mem, ite_eq_right (by have := (mem_Ico.1 hk).1; omega),
      smul_zero]
  rwa [map_add, map_smul, e1, e2, smul_zero, add_zero] at h1

/-- The dyadic estimates for blocks of length `2 ^ m`. -/
theorem dyadic_block_bounds (b : SchauderBasis ℂ X) {K : ℝ} (hK : ∀ n, ‖b.proj n‖ ≤ K)
    (α : ℕ → ℂ) (m : ℕ) : ∀ a : ℕ,
    (1 - cosAngle K) ^ m * ∑ k ∈ Ico a (a + 2 ^ m), ‖α k • b k‖ ^ 2
        ≤ ‖∑ k ∈ Ico a (a + 2 ^ m), α k • b k‖ ^ 2 ∧
      ‖∑ k ∈ Ico a (a + 2 ^ m), α k • b k‖ ^ 2
        ≤ (1 + cosAngle K) ^ m * ∑ k ∈ Ico a (a + 2 ^ m), ‖α k • b k‖ ^ 2 := by
  have hK1 := one_le_of_proj_bound b hK
  have hs0 := cosAngle_nonneg K
  have hs1 := cosAngle_lt_one hK1
  induction m with
  | zero => intro a; simp
  | succ m ih =>
    intro a
    have e : a + 2 ^ (m + 1) = a + 2 ^ m + 2 ^ m := by ring
    have h1 := ih a
    have h2 := ih (a + 2 ^ m)
    have h3 := normSq_add_bounds hK1
      (norm_block_le b hK α a (a + 2 ^ m) (a + 2 ^ m + 2 ^ m))
    rw [e, ← sum_Ico_consecutive (fun k => α k • b k) (Nat.le_add_right a (2 ^ m))
      (Nat.le_add_right (a + 2 ^ m) (2 ^ m)),
      ← sum_Ico_consecutive (fun k => ‖α k • b k‖ ^ 2) (Nat.le_add_right a (2 ^ m))
      (Nat.le_add_right (a + 2 ^ m) (2 ^ m))]
    constructor
    · refine le_trans ?_ h3.1
      rw [pow_succ (1 - cosAngle K) m, mul_comm ((1 - cosAngle K) ^ m), mul_assoc, mul_add]
      exact mul_le_mul_of_nonneg_left (add_le_add h1.1 h2.1) (by linarith)
    · refine h3.2.trans ?_
      rw [pow_succ (1 + cosAngle K) m, mul_comm ((1 + cosAngle K) ^ m), mul_assoc,
        mul_add ((1 + cosAngle K) ^ m)]
      exact mul_le_mul_of_nonneg_left (add_le_add h1.2 h2.2) (by linarith)

/-- The dyadic estimates for the first `N` basis vectors, where `N ≤ 2 ^ m`. -/
theorem initial_block_bounds (b : SchauderBasis ℂ X) {K : ℝ} (hK : ∀ n, ‖b.proj n‖ ≤ K)
    (α : ℕ → ℂ) {N m : ℕ} (hN : N ≤ 2 ^ m) :
    (1 - cosAngle K) ^ m * ∑ k ∈ range N, ‖α k • b k‖ ^ 2 ≤ ‖∑ k ∈ range N, α k • b k‖ ^ 2 ∧
      ‖∑ k ∈ range N, α k • b k‖ ^ 2
        ≤ (1 + cosAngle K) ^ m * ∑ k ∈ range N, ‖α k • b k‖ ^ 2 := by
  have h := dyadic_block_bounds b hK (fun k => if k < N then α k else 0) m 0
  have hf : (range (2 ^ m)).filter (· < N) = range N := by
    ext k; simp only [mem_filter, mem_range]; omega
  have e1 : ∑ k ∈ range (2 ^ m), (if k < N then α k else 0) • b k = ∑ k ∈ range N, α k • b k := by
    simp only [ite_smul, zero_smul]
    rw [← sum_filter, hf]
  have e2 : ∑ k ∈ range (2 ^ m), ‖(if k < N then α k else 0) • b k‖ ^ 2
      = ∑ k ∈ range N, ‖α k • b k‖ ^ 2 := by
    rw [← hf, sum_filter]
    exact sum_congr rfl fun k _ => by split_ifs <;> simp
  rwa [zero_add, Nat.Ico_zero_eq_range, e1, e2] at h

/-- Every term of a finite sum is bounded by `2 K` times the norm of the sum. -/
theorem norm_term_le (b : SchauderBasis ℂ X) {K : ℝ} (hK : ∀ n, ‖b.proj n‖ ≤ K) (α : ℕ → ℂ)
    {N k : ℕ} (hk : k < N) : ‖α k • b k‖ ≤ 2 * K * ‖∑ j ∈ range N, α j • b j‖ := by
  have key : ∀ n ≤ N, b.proj n (∑ j ∈ range N, α j • b j) = ∑ j ∈ range n, α j • b j := by
    intro n hn
    rw [map_sum]
    simp only [map_smul, SchauderBasis.proj_apply_basis_mem, smul_ite, smul_zero]
    rw [← sum_filter]
    congr 1
    ext j; simp only [mem_filter, mem_range]; omega
  have e : α k • b k = b.proj (k + 1) (∑ j ∈ range N, α j • b j)
      - b.proj k (∑ j ∈ range N, α j • b j) := by
    rw [key _ hk, key _ hk.le, sum_range_succ, add_sub_cancel_left]
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  linarith [(b.proj (k + 1)).le_of_opNorm_le (hK _) (∑ j ∈ range N, α j • b j),
    (b.proj k).le_of_opNorm_le (hK _) (∑ j ∈ range N, α j • b j)]

/-! ### Powers of `N` -/

theorem exists_dyadic {N : ℕ} (hN : 1 ≤ N) : ∃ m : ℕ, N ≤ 2 ^ m ∧ 2 ^ m ≤ 2 * N := by
  refine ⟨Nat.clog 2 N, Nat.le_pow_clog (by norm_num) N, ?_⟩
  rcases hN.eq_or_lt with h | h
  · rw [← h]; simp
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) h
    have h2 : 0 < Nat.clog 2 N := Nat.clog_pos (by norm_num) h
    have h3 : 2 ^ Nat.clog 2 N = 2 * 2 ^ (Nat.clog 2 N).pred := by
      rw [← pow_succ']
      congr 1
      exact (Nat.succ_pred_eq_of_pos h2).symm
    omega

/-- Powers of `r ≥ 1` with exponent the dyadic logarithm of `N`. -/
theorem pow_dyadic_le {r : ℝ} (hr : 1 ≤ r) {N m : ℕ} (h : 2 ^ m ≤ 2 * N) :
    r ^ m ≤ r * (N : ℝ) ^ Real.logb 2 r := by
  have hr0 : 0 < r := by linarith
  have hL : 0 ≤ Real.logb 2 r := Real.logb_nonneg (by norm_num) hr
  have e : ((2 : ℝ) ^ m) ^ Real.logb 2 r = r ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) hr0, Real.rpow_natCast]
  have h' : (2 : ℝ) ^ m ≤ 2 * N := by exact_mod_cast h
  rw [← e]
  refine (Real.rpow_le_rpow (by positivity) h' hL).trans (le_of_eq ?_)
  rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _),
    Real.rpow_logb (by norm_num) (by norm_num) hr0]

/-- The exponent `(1 + log₂ (1 + √(1 - K⁻²))) / 2`. -/
noncomputable def growthExp (K : ℝ) : ℝ := (1 + Real.logb 2 (1 + cosAngle K)) / 2

theorem growthExp_mem {K : ℝ} (hK : 1 ≤ K) : 1 / 2 ≤ growthExp K ∧ growthExp K < 1 := by
  have h0 := cosAngle_nonneg K
  have h1 := cosAngle_lt_one hK
  have h2 : 0 ≤ Real.logb 2 (1 + cosAngle K) := Real.logb_nonneg (by norm_num) (by linarith)
  have h3 : Real.logb 2 (1 + cosAngle K) < 1 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by linarith), Real.rpow_one]; linarith
  unfold growthExp
  constructor <;> linarith

/-- **Partial multipliers.** Let `b` be a Schauder basis of a Hilbert space whose partial sum
projections are bounded by `K`. Then multipliers with coefficients of modulus at most one satisfy
`‖∑_{k < N} c_k α_k b_k‖ ≤ 2 √2 K N ^ γ ‖∑_{k < N} α_k b_k‖`, where
`γ = (1 + log₂ (1 + √(1 - K⁻²))) / 2 < 1`. -/
theorem partial_multiplier_bound (b : SchauderBasis ℂ X) {K : ℝ} (hK : ∀ n, ‖b.proj n‖ ≤ K) {N : ℕ}
    (hN : 1 ≤ N) (c α : ℕ → ℂ) (hc : ∀ k < N, ‖c k‖ ≤ 1) :
    ‖∑ k ∈ range N, (c k * α k) • b k‖
      ≤ 2 * √2 * K * (N : ℝ) ^ growthExp K * ‖∑ k ∈ range N, α k • b k‖ := by
  have hK1 := one_le_of_proj_bound b hK
  have hs0 := cosAngle_nonneg K
  have hs1 := cosAngle_lt_one hK1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨m, hm1, hm2⟩ := exists_dyadic hN
  set x := ‖∑ k ∈ range N, α k • b k‖ with hx
  have h1 := (initial_block_bounds b hK (fun k => c k * α k) hm1).2
  have h2 : ∑ k ∈ range N, ‖(c k * α k) • b k‖ ^ 2 ≤ N * (2 * K * x) ^ 2 := by
    calc ∑ k ∈ range N, ‖(c k * α k) • b k‖ ^ 2 ≤ ∑ _k ∈ range N, (2 * K * x) ^ 2 := by
          refine sum_le_sum fun k hk => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          have hk' := mem_range.1 hk
          rw [mul_smul, norm_smul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hc k hk')).trans (norm_term_le b hK α hk')
      _ = _ := by simp
  have h3 : (1 + cosAngle K) ^ m ≤ 2 * (N : ℝ) ^ Real.logb 2 (1 + cosAngle K) :=
    (pow_dyadic_le (by linarith) hm2).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have e : ((N : ℝ) ^ growthExp K) ^ 2 = N * (N : ℝ) ^ Real.logb 2 (1 + cosAngle K) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, growthExp]
    rw [show (1 + Real.logb 2 (1 + cosAngle K)) / 2 * ((2 : ℕ) : ℝ)
      = 1 + Real.logb 2 (1 + cosAngle K) by push_cast; ring, Real.rpow_add hN0, Real.rpow_one]
  refine le_of_sq_le_sq ?_ (by positivity)
  calc _ ≤ (1 + cosAngle K) ^ m * ∑ k ∈ range N, ‖(c k * α k) • b k‖ ^ 2 := h1
    _ ≤ (2 * (N : ℝ) ^ Real.logb 2 (1 + cosAngle K)) * (N * (2 * K * x) ^ 2) :=
        mul_le_mul h3 h2 (sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = (2 * √2 * K * (N : ℝ) ^ growthExp K * x) ^ 2 := by
        have e2 : (2 * √2 * K * (N : ℝ) ^ growthExp K * x) ^ 2
            = 2 ^ 2 * √2 ^ 2 * K ^ 2 * ((N : ℝ) ^ growthExp K) ^ 2 * x ^ 2 := by ring
        rw [e2, e, Real.sq_sqrt (by norm_num)]
        ring

/-- The number `K + √(K² - 1)`. -/
noncomputable def ratioBase (K : ℝ) : ℝ := K + √(K ^ 2 - 1)

theorem ratioBase_eq {K : ℝ} (hK : 1 ≤ K) : ratioBase K = K * (1 + cosAngle K) := by
  have h : K * cosAngle K = √(K ^ 2 - 1) := by
    rw [cosAngle, ← Real.sqrt_sq (show 0 ≤ K by linarith), ← Real.sqrt_mul (by positivity),
      Real.sqrt_sq (show 0 ≤ K by linarith)]
    congr 1
    field_simp
  rw [ratioBase, mul_add, h, mul_one]

theorem ratioBase_sq_mul {K : ℝ} (hK : 1 ≤ K) :
    ratioBase K ^ 2 * (1 - cosAngle K) = 1 + cosAngle K := by
  have h := cosAngle_sq hK
  have hK2 : K ^ 2 * (1 - cosAngle K ^ 2) = 1 := by
    rw [h]; field_simp; ring
  rw [ratioBase_eq hK]
  linear_combination (1 + cosAngle K) * hK2

/-- **Partial multipliers, small basis constant.** With `ρ = K + √(K² - 1)` the multipliers with
coefficients of modulus at most one satisfy
`‖∑_{k < N} c_k α_k b_k‖ ≤ ρ N ^ (log₂ ρ) ‖∑_{k < N} α_k b_k‖`. The exponent tends to `0` as
`K → 1`. -/
theorem partial_multiplier_bound_ratio (b : SchauderBasis ℂ X) {K : ℝ} (hK : ∀ n, ‖b.proj n‖ ≤ K)
    {N : ℕ} (hN : 1 ≤ N) (c α : ℕ → ℂ) (hc : ∀ k < N, ‖c k‖ ≤ 1) :
    ‖∑ k ∈ range N, (c k * α k) • b k‖
      ≤ ratioBase K * (N : ℝ) ^ Real.logb 2 (ratioBase K) * ‖∑ k ∈ range N, α k • b k‖ := by
  have hK1 := one_le_of_proj_bound b hK
  have hs0 := cosAngle_nonneg K
  have hs1 := cosAngle_lt_one hK1
  have hρ : 1 ≤ ratioBase K := hK1.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  obtain ⟨m, hm1, hm2⟩ := exists_dyadic hN
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_dyadic_le hρ hm2) (norm_nonneg _))
  have h1 := (initial_block_bounds b hK (fun k => c k * α k) hm1).2
  have h2 := (initial_block_bounds b hK α hm1).1
  have h3 : ∑ k ∈ range N, ‖(c k * α k) • b k‖ ^ 2 ≤ ∑ k ∈ range N, ‖α k • b k‖ ^ 2 := by
    refine sum_le_sum fun k hk => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [mul_smul, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc k (mem_range.1 hk))
  refine le_of_sq_le_sq ?_ (by positivity)
  calc _ ≤ (1 + cosAngle K) ^ m * ∑ k ∈ range N, ‖(c k * α k) • b k‖ ^ 2 := h1
    _ ≤ (1 + cosAngle K) ^ m * ∑ k ∈ range N, ‖α k • b k‖ ^ 2 :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (ratioBase K ^ 2) ^ m * ((1 - cosAngle K) ^ m * ∑ k ∈ range N, ‖α k • b k‖ ^ 2) := by
        rw [← mul_assoc, ← mul_pow, ratioBase_sq_mul hK1]
    _ ≤ (ratioBase K ^ 2) ^ m * ‖∑ k ∈ range N, α k • b k‖ ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

end Blocks

end DualInverseAndGurariiJames
