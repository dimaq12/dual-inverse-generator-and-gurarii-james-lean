import DualInverseAndGurariiJames.PeriodicOrbits

/-!
# Unconditional bases, multipliers of bounded variation

Schauder bases are those of Mathlib: `SchauderBasis ℂ X` consists of the basis vectors `b k`, the
continuous coordinate functionals `b.coord k`, biorthogonality, and convergence of the partial sums
`b.proj n x = ∑_{k < n} b.coord k x • b k` to `x`. No normalisation is assumed.
-/

namespace DualInverseAndGurariiJames

open Finset Filter Topology

section Unconditional

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A Schauder basis is unconditional if every expansion converges unconditionally. A basis which is
not unconditional is called conditional. -/
def IsUnconditional (b : SchauderBasis ℂ X) : Prop :=
  ∀ x, Summable fun k => b.coord k x • b k

/-- The projections of an unconditional basis onto finite sets of coordinates are uniformly
bounded. -/
theorem IsUnconditional.exists_norm_sum_le [CompleteSpace X] {b : SchauderBasis ℂ X}
    (h : IsUnconditional b) :
    ∃ C, ∀ (A : Finset ℕ) (x : X), ‖∑ k ∈ A, b.coord k x • b k‖ ≤ C * ‖x‖ := by
  have hsum : ∀ x, HasSum (fun k => b.coord k x • b k) x := by
    intro x
    have h2 := b.tendsto_proj x
    simp only [SchauderBasis.proj_apply] at h2
    have h1 := (h x).hasSum
    rwa [tendsto_nhds_unique h1.tendsto_sum_nat h2] at h1
  let u : UnconditionalSchauderBasis ℕ ℂ X :=
    { basis := b.basis
      coord := b.coord
      ortho := b.ortho
      expansion := fun x => hsum x }
  obtain ⟨C, hC⟩ := UnconditionalSchauderBasis.exists_norm_proj_le u
  refine ⟨C, fun A x => ?_⟩
  have := (u.proj A).le_of_opNorm_le (hC A) x
  rwa [GeneralSchauderBasis.proj_apply] at this

/-- The entries of the identity matrix, for an arbitrary decision procedure for equality. -/
theorem single_apply_nat (inst : DecidableEq ℕ) (j k : ℕ) :
    (Pi.single k (1 : ℂ) : ℕ → ℂ) j = @ite ℂ (j = k) (instDecidableEqNat j k) 1 0 := by
  by_cases h : j = k
  · subst h; simp
  · simp [h]

/-- The value of a coordinate functional at a basis vector. -/
theorem coord_basis (b : SchauderBasis ℂ X) (j k : ℕ) :
    b.coord j (b k) = if j = k then 1 else 0 := by
  rw [b.ortho, single_apply_nat]

/-- Two bounded operators which agree on a Schauder basis are equal. -/
theorem ext_basis (b : SchauderBasis ℂ X) {F G : X →L[ℂ] X} (h : ∀ k, F (b k) = G (b k)) :
    F = G := by
  ext x
  have h1 := (F.continuous.tendsto x).comp (b.tendsto_proj x)
  have h2 := (G.continuous.tendsto x).comp (b.tendsto_proj x)
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  simp [h]

/-- A diagonal operator acts on the coordinates. -/
theorem coord_diagonal (b : SchauderBasis ℂ X) {F : X →L[ℂ] X} {c : ℕ → ℂ}
    (h : ∀ k, F (b k) = c k • b k) (j : ℕ) (x : X) : b.coord j (F x) = c j * b.coord j x := by
  have h1 := (((b.coord j).comp F).continuous.tendsto x).comp (b.tendsto_proj x)
  have h2 := (((c j) • b.coord j).continuous.tendsto x).comp (b.tendsto_proj x)
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  simp only [Function.comp_apply, SchauderBasis.proj_apply, map_sum, map_smul,
    ContinuousLinearMap.comp_apply, smul_apply, h, coord_basis, smul_eq_mul]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : j = k
  · subst hk; ring
  · simp [hk]

/-- A bounded diagonal operator with nonzero eigenvalues is injective. -/
theorem injective_diagonal (b : SchauderBasis ℂ X) {F : X →L[ℂ] X} {c : ℕ → ℂ}
    (h : ∀ k, F (b k) = c k • b k) (hc : ∀ k, c k ≠ 0) : Function.Injective F := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h0 : ∀ j, b.coord j x = 0 := fun j => by
    have := coord_diagonal b h j x
    rw [hx, map_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (hc j)
  have ht := b.tendsto_proj x
  simp only [SchauderBasis.proj_apply, h0, zero_smul, sum_const_zero] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds |>.symm ▸ rfl

/-- A bounded diagonal operator with nonzero eigenvalues has dense range. -/
theorem denseRange_diagonal (b : SchauderBasis ℂ X) {F : X →L[ℂ] X} {c : ℕ → ℂ}
    (h : ∀ k, F (b k) = c k • b k) (hc : ∀ k, c k ≠ 0) : DenseRange F := by
  intro x
  refine mem_closure_of_tendsto (b.tendsto_proj x) (Eventually.of_forall fun n => ?_)
  refine ⟨∑ k ∈ range n, (b.coord k x * (c k)⁻¹) • b k, ?_⟩
  rw [map_sum, SchauderBasis.proj_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [map_smul, h, smul_smul, mul_assoc, inv_mul_cancel₀ (hc k), mul_one]

/-- The inverse of a bounded diagonal operator `F` with nonzero eigenvalues `c k` is the closure of
the operator `b k ↦ (c k)⁻¹ • b k` on the linear span of the basis. -/
theorem inverseGraph_eq_closure (b : SchauderBasis ℂ X) {F : X →L[ℂ] X} {c : ℕ → ℂ}
    (h : ∀ k, F (b k) = c k • b k) (hc : ∀ k, c k ≠ 0) :
    inverseGraph F
      = closure (Submodule.span ℂ (Set.range fun k => (b k, (c k)⁻¹ • b k)) : Set (X × X)) := by
  apply Set.Subset.antisymm
  · rintro ⟨x, z⟩ hz
    have hz' : F z = x := hz
    subst hz'
    have t1 := ((F.continuous.tendsto z).comp (b.tendsto_proj z)).prodMk_nhds (b.tendsto_proj z)
    refine mem_closure_of_tendsto t1 (Eventually.of_forall fun n => ?_)
    have : ((F ∘ fun n => b.proj n z) n, b.proj n z)
        = ∑ k ∈ range n, (b.coord k z * c k) • ((b k, (c k)⁻¹ • b k) : X × X) := by
      simp only [Function.comp_apply, SchauderBasis.proj_apply, map_sum, map_smul, h]
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
        change ∑ k ∈ range n, b.coord k z • c k • b k = _
        refine sum_congr rfl fun k _ => ?_
        rw [Prod.smul_fst, smul_smul]
      · rw [Prod.snd_sum]
        change ∑ k ∈ range n, b.coord k z • b k = _
        refine sum_congr rfl fun k _ => ?_
        rw [Prod.smul_snd, smul_smul, mul_assoc, mul_inv_cancel₀ (hc k), mul_one]
    rw [this]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · have hcl : IsClosed (inverseGraph F) :=
      isClosed_eq (F.continuous.comp continuous_snd) continuous_fst
    refine closure_minimal ?_ hcl
    let L : Submodule ℂ (X × X) :=
      LinearMap.ker ((F.toLinearMap.comp (LinearMap.snd ℂ X X)) - LinearMap.fst ℂ X X)
    have hL : (L : Set (X × X)) = inverseGraph F := by
      ext p; simp [L, inverseGraph, sub_eq_zero]
    rw [← hL]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    rw [hL]
    simp [inverseGraph, h, smul_smul, inv_mul_cancel₀ (hc k)]

end Unconditional

section Multipliers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- The multiplier with the coefficients `c`, a sequence of bounded variation with limit `l`,
obtained by summation by parts. -/
noncomputable def multiplier (b : SchauderBasis ℂ X) (c : ℕ → ℂ) (l : ℂ) : X →L[ℂ] X :=
  l • 1 - ∑' k, (c (k + 1) - c k) • b.proj (k + 1)

omit [CompleteSpace X] in
theorem summable_multiplier {b : SchauderBasis ℂ X} {K : ℝ} (hK : ∀ n, ‖b.proj n‖ ≤ K) {c : ℕ → ℂ}
    (hc : Summable fun k => ‖c (k + 1) - c k‖) :
    Summable fun k => ‖(c (k + 1) - c k) • b.proj (k + 1)‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (hc.mul_right K)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hK _) (norm_nonneg _)

/-- The multiplier acts on the basis by the coefficients. -/
theorem multiplier_basis {b : SchauderBasis ℂ X} {K : ℝ} (hK : ∀ n, ‖b.proj n‖ ≤ K) {c : ℕ → ℂ}
    {l : ℂ} (hc : Summable fun k => ‖c (k + 1) - c k‖) (hl : Tendsto c atTop (𝓝 l)) (j : ℕ) :
    multiplier b c l (b j) = c j • b j := by
  have hs := ((summable_multiplier hK hc).of_norm.hasSum.mapL
    (ContinuousLinearMap.apply ℂ X (b j))).tendsto_sum_nat
  simp only [ContinuousLinearMap.apply_apply, smul_apply,
    SchauderBasis.proj_apply_basis_mem] at hs
  have hval : ∀ N, ∑ k ∈ range (j + N), (c (k + 1) - c k) • (if j < k + 1 then b j else 0)
      = (c (j + N) - c j) • b j := by
    intro N
    induction N with
    | zero =>
      rw [add_zero, sub_self, zero_smul]
      refine sum_eq_zero fun k hk => ?_
      rw [ite_eq_right (by have := mem_range.1 hk; omega), smul_zero]
    | succ N ih =>
      rw [← add_assoc, sum_range_succ, ih, ite_eq_left (by omega), ← add_smul]
      congr 1; ring
  have ht : Tendsto (fun N => (c (j + N) - c j) • b j) atTop (𝓝 ((l - c j) • b j)) := by
    refine Tendsto.smul_const (Tendsto.sub_const ?_ _) _
    simpa [add_comm] using (tendsto_add_atTop_iff_nat j).2 hl
  have hs' := (tendsto_add_atTop_iff_nat j).2 hs
  have e := tendsto_nhds_unique (hs'.congr fun N => by rw [add_comm N j, hval]) ht
  rw [multiplier, sub_apply, e, smul_apply, one_apply_eq_self, ← sub_smul,
    sub_sub_cancel]

omit [CompleteSpace X] in
/-- The norm of a multiplier is at most `|l| + K V`, where `V` bounds the variation of the
coefficients and `K` the partial sum projections. -/
theorem norm_multiplier_le {b : SchauderBasis ℂ X} {K : ℝ} (hK : ∀ n, ‖b.proj n‖ ≤ K) {c : ℕ → ℂ}
    {l : ℂ} {V : ℝ} (hV : ∀ n, ∑ k ∈ range n, ‖c (k + 1) - c k‖ ≤ V) :
    ‖multiplier b c l‖ ≤ ‖l‖ + K * V := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hc : Summable fun k => ‖c (k + 1) - c k‖ :=
    summable_of_sum_range_le (fun _ => norm_nonneg _) hV
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le
  · refine (norm_tsum_le_tsum_norm (summable_multiplier hK hc)).trans ?_
    refine ((summable_multiplier hK hc).tsum_le_tsum (fun k => ?_) (hc.mul_left K)).trans ?_
    · rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _)
    · rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left
        (Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) hV) hK0

end Multipliers

section Hilbert

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

/-- A Schauder basis of a Hilbert space with two-sided `ℓ²` estimates is unconditional. -/
theorem isUnconditional_of_estimates (b : SchauderBasis ℂ X) {C : ℝ}
    (h : ∀ (s : Finset ℕ) (α : ℕ → ℂ),
      ∑ k ∈ s, ‖α k • b k‖ ^ 2 ≤ C * ‖∑ k ∈ s, α k • b k‖ ^ 2 ∧
        ‖∑ k ∈ s, α k • b k‖ ^ 2 ≤ C * ∑ k ∈ s, ‖α k • b k‖ ^ 2) : IsUnconditional b := by
  intro x
  obtain ⟨K, hK⟩ := b.exists_norm_proj_le
  have hC : 0 ≤ C := by
    have h1 := (h {0} 1).1
    simp only [Pi.one_apply, one_smul, sum_singleton] at h1
    have h0 : b 0 ≠ 0 := b.linearIndependent.ne_zero 0
    have : 0 < ‖b 0‖ ^ 2 := by positivity
    nlinarith
  have hs : Summable fun k => ‖b.coord k x • b k‖ ^ 2 := by
    refine summable_of_sum_range_le (c := C * (K * ‖x‖) ^ 2) (fun _ => by positivity) fun n => ?_
    refine ((h (range n) fun k => b.coord k x).1).trans ?_
    have := (b.proj n).le_of_opNorm_le (hK n) x
    rw [SchauderBasis.proj_apply] at this
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) this 2) hC
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨s, hs'⟩ := summable_iff_vanishing_norm.1 hs (ε ^ 2 / (C + 1)) (by positivity)
  refine ⟨s, fun t ht => ?_⟩
  have h1 := hs' t ht
  rw [Real.norm_of_nonneg (sum_nonneg fun _ _ => by positivity)] at h1
  have h2 := (h t fun k => b.coord k x).2
  have h3 : C * ∑ k ∈ t, ‖b.coord k x • b k‖ ^ 2 < ε ^ 2 := by
    rw [lt_div_iff₀ (by positivity)] at h1
    have : 0 ≤ ∑ k ∈ t, ‖b.coord k x • b k‖ ^ 2 := sum_nonneg fun _ _ => by positivity
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (h2.trans_lt h3)

/-- **Integer frequencies force unconditionality.** If a strongly continuous semigroup on a Hilbert
space has a generator with the eigenvectors of a Schauder basis and the eigenvalues `a + i n_k`,
where the `n_k` are distinct integers, then the basis is unconditional. -/
theorem isUnconditional_of_semigroup (b : SchauderBasis ℂ X) {S : ℝ → X →L[ℂ] X}
    (hS : IsC0Semigroup S) {a : ℂ} {n : ℕ → ℤ} (hn : Function.Injective n)
    (hgen : ∀ k, (b k, (a + Complex.I * n k) • b k) ∈ generatorGraph S) : IsUnconditional b := by
  obtain ⟨M, hM⟩ := semigroup_locally_bounded hS (2 * Real.pi)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, by positivity⟩)
  refine isUnconditional_of_estimates b (C := (Real.exp (2 * Real.pi * |a.re|) * M) ^ 2)
    fun s α => riesz_estimates hS hn hgen (fun t ht => ?_) s α
  rw [norm_smul, Complex.norm_exp]
  refine mul_le_mul (Real.exp_le_exp.2 ?_) (hM t ht) (norm_nonneg _) (Real.exp_pos _).le
  have h1 : (-((t : ℂ) * a)).re = t * (-a.re) := by simp
  rw [h1]
  calc t * (-a.re) ≤ t * |a.re| := mul_le_mul_of_nonneg_left (neg_le_abs _) ht.1
    _ ≤ 2 * Real.pi * |a.re| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)

end Hilbert

end DualInverseAndGurariiJames
