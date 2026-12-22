import DualInverseAndGurariiJames.InverseOperators

/-!
# An explicit conditional basis of a separable Hilbert space

Let `(e_n)` and `(f_n)` together be an orthonormal basis of `ℓ²(ℕ ⊕ ℕ)`, and let `w` be a
nonnegative sequence with `∑ w d = ∞` and `∑ d (w d)² < ∞`. The vectors
`e_n + ∑_d w d • f_(n+d)` and `f_n`, taken alternately, form a conditional Schauder basis. The
second condition on `w` bounds the partial sum projections by a Hilbert-Schmidt estimate; the first
one makes the projections onto the vectors of the first kind unbounded.
-/

namespace DualInverseAndGurariiJames

open Finset Filter Topology
open scoped InnerProductSpace

/-! ### The weight -/

/-- The weight `w d = 1 / (d (log₂ d + 1))`, with `w 0 = 0`. -/
noncomputable def wt (d : ℕ) : ℝ := 1 / (d * (Nat.log 2 d + 1))

theorem wt_nonneg (d : ℕ) : 0 ≤ wt d := by unfold wt; positivity

theorem wt_two_pow (k : ℕ) : (2 : ℝ) ^ k * wt (2 ^ k) = 1 / ((k : ℝ) + 1) := by
  unfold wt
  rw [Nat.log_pow (by norm_num)]
  push_cast
  field_simp

theorem wt_antitone {m n : ℕ} (hm : 0 < m) (h : m ≤ n) : wt n ≤ wt m := by
  unfold wt
  have h1 : (m : ℝ) ≤ n := by exact_mod_cast h
  have h2 : (Nat.log 2 m : ℝ) ≤ Nat.log 2 n := by exact_mod_cast Nat.log_mono_right h
  have h3 : (0 : ℝ) < m := by exact_mod_cast hm
  gcongr

theorem not_summable_wt : ¬ Summable wt := by
  rw [← summable_condensed_iff_of_nonneg wt_nonneg fun m n hm h => wt_antitone hm h]
  simp_rw [wt_two_pow]
  intro h
  refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 ?_)
  simpa using h

theorem mul_wt_sq (d : ℕ) : (d : ℝ) * wt d ^ 2 = 1 / (d * ((Nat.log 2 d : ℝ) + 1) ^ 2) := by
  unfold wt
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h; simp
  · have : (0 : ℝ) < d := by exact_mod_cast h
    field_simp

theorem summable_mul_wt_sq : Summable fun d : ℕ => (d : ℝ) * wt d ^ 2 := by
  rw [← summable_condensed_iff_of_nonneg (fun d => by positivity)]
  · have e : ∀ k : ℕ, (2 : ℝ) ^ k * (((2 ^ k : ℕ) : ℝ) * wt (2 ^ k) ^ 2)
        = 1 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
      intro k
      have h := wt_two_pow k
      calc (2 : ℝ) ^ k * (((2 ^ k : ℕ) : ℝ) * wt (2 ^ k) ^ 2)
          = ((2 : ℝ) ^ k * wt (2 ^ k)) ^ 2 := by push_cast; ring
        _ = _ := by rw [h]; push_cast; rw [div_pow, one_pow]
    simp_rw [e]
    exact (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  · intro m n hm h
    rw [mul_wt_sq, mul_wt_sq]
    have h1 : (m : ℝ) ≤ n := by exact_mod_cast h
    have h2 : (Nat.log 2 m : ℝ) ≤ Nat.log 2 n := by exact_mod_cast Nat.log_mono_right h
    have h3 : (0 : ℝ) < m := by exact_mod_cast hm
    gcongr

theorem summable_wt_sq : Summable fun d => wt d ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun d => ?_) summable_mul_wt_sq
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h; simp [wt]
  · exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast h)

/-- The square of the norm of the tail `(w d)_{d ≥ j}`. -/
noncomputable def tailSq (j : ℕ) : ℝ := ∑' d, if j ≤ d then wt d ^ 2 else 0

theorem summable_tailSq (j : ℕ) : Summable fun d => if j ≤ d then wt d ^ 2 else 0 := by
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_) summable_wt_sq
  · split_ifs <;> positivity
  · split_ifs
    · exact le_rfl
    · positivity

/-- The Hilbert-Schmidt bound: `∑_{n < m} ∑_{d ≥ m - n} (w d)² ≤ ∑_d d (w d)²`. -/
theorem sum_tailSq_le (m : ℕ) :
    ∑ n ∈ range m, tailSq (m - n) ≤ ∑' d : ℕ, (d : ℝ) * wt d ^ 2 := by
  unfold tailSq
  rw [← Summable.tsum_finsetSum fun n _ => summable_tailSq (m - n)]
  refine Summable.tsum_le_tsum (fun d => ?_) (summable_sum fun n _ => summable_tailSq (m - n))
    summable_mul_wt_sq
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have : (range m).filter (fun n => m - n ≤ d) ⊆ Ico (m - d) m := by
    intro n hn
    simp only [mem_filter, mem_range, mem_Ico] at hn ⊢
    omega
  have h := card_le_card this
  rw [Nat.card_Ico] at h
  exact_mod_cast h.trans (by omega)

/-! ### The vectors -/

/-- The Hilbert space `ℓ²(ℕ ⊕ ℕ)`. -/
abbrev PairSpace : Type := lp (fun _ : ℕ ⊕ ℕ => ℂ) 2

theorem normSq_pairSpace (f : PairSpace) : ‖f‖ ^ 2 = ∑' i, ‖f i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) f
  simpa using h

theorem sum_normSq_le (f : PairSpace) (s : Finset (ℕ ⊕ ℕ)) : ∑ i ∈ s, ‖f i‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) f s
  simpa using h

/-- The coordinates of `∑_{d ≥ j} w d • f_(n+d)`. -/
noncomputable def tailFun (n j : ℕ) : ℕ ⊕ ℕ → ℂ :=
  Sum.elim 0 fun i => if n + j ≤ i then (wt (i - n) : ℂ) else 0

theorem inr_add_injective (n : ℕ) : Function.Injective fun d : ℕ => (Sum.inr (n + d) : ℕ ⊕ ℕ) :=
  fun a b h => by simpa using h

theorem tailFun_eq_zero (n j : ℕ) (x : ℕ ⊕ ℕ)
    (hx : x ∉ Set.range fun d : ℕ => (Sum.inr (n + d) : ℕ ⊕ ℕ)) : ‖tailFun n j x‖ ^ 2 = 0 := by
  rcases x with p | i
  · simp [tailFun]
  · have : ¬ n + j ≤ i := fun h => hx ⟨i - n, by simp; omega⟩
    simp [tailFun, this]

theorem tailFun_add (n j d : ℕ) :
    ‖tailFun n j (Sum.inr (n + d))‖ ^ 2 = if j ≤ d then wt d ^ 2 else 0 := by
  by_cases h : j ≤ d <;> simp [tailFun, h]

theorem memlp_tailFun (n j : ℕ) : Memℓp (tailFun n j) 2 := by
  refine memℓp_gen ?_
  have h : Summable fun x => ‖tailFun n j x‖ ^ 2 := by
    rw [← (inr_add_injective n).summable_iff (tailFun_eq_zero n j)]
    simpa only [Function.comp_def, tailFun_add] using summable_tailSq j
  simpa using h

/-- The vector `∑_{d ≥ j} w d • f_(n+d)`. -/
noncomputable def tailVec (n j : ℕ) : PairSpace := ⟨tailFun n j, memlp_tailFun n j⟩

theorem tailVec_inl (n j p : ℕ) : tailVec n j (Sum.inl p) = 0 := rfl

theorem tailVec_inr (n j i : ℕ) :
    tailVec n j (Sum.inr i) = if n + j ≤ i then (wt (i - n) : ℂ) else 0 := rfl

theorem normSq_tailVec (n j : ℕ) : ‖tailVec n j‖ ^ 2 = tailSq j := by
  rw [normSq_pairSpace, tailSq, ← (inr_add_injective n).tsum_eq]
  · exact tsum_congr fun d => tailFun_add n j d
  · intro x hx
    by_contra h
    exact hx (tailFun_eq_zero n j x h)

/-- The first orthonormal sequence. -/
noncomputable def eVec (n : ℕ) : PairSpace := lp.single 2 (Sum.inl n) 1

/-- The second orthonormal sequence. -/
noncomputable def fVec (n : ℕ) : PairSpace := lp.single 2 (Sum.inr n) 1

theorem eVec_inl (n p : ℕ) : eVec n (Sum.inl p) = if p = n then 1 else 0 := by
  rw [eVec, lp.single_apply, Pi.single_apply]; simp

theorem eVec_inr (n i : ℕ) : eVec n (Sum.inr i) = 0 := by
  rw [eVec, lp.single_apply, Pi.single_apply]; simp

theorem fVec_inl (n p : ℕ) : fVec n (Sum.inl p) = 0 := by
  rw [fVec, lp.single_apply, Pi.single_apply]; simp

theorem fVec_inr (n i : ℕ) : fVec n (Sum.inr i) = if i = n then 1 else 0 := by
  rw [fVec, lp.single_apply, Pi.single_apply]; simp

theorem tailVec_succ (n j : ℕ) :
    tailVec n j = (wt j : ℂ) • fVec (n + j) + tailVec n (j + 1) := by
  apply lp.ext
  funext x
  rcases x with p | i
  · rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, tailVec_inl, tailVec_inl, fVec_inl,
      smul_zero, add_zero]
  · simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, tailVec_inr, fVec_inr,
      smul_eq_mul]
    rcases lt_trichotomy i (n + j) with h | h | h
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; simp
    · subst h; simp
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; simp

/-- The basis: `e_n + ∑_d w d • f_(n+d)` at the place `2n`, and `f_n` at the place `2n + 1`. -/
noncomputable def vec (k : ℕ) : PairSpace :=
  if k % 2 = 0 then eVec (k / 2) + tailVec (k / 2) 0 else fVec (k / 2)

theorem vec_even (n : ℕ) : vec (2 * n) = eVec n + tailVec n 0 := by simp [vec]

theorem vec_odd (n : ℕ) : vec (2 * n + 1) = fVec n := by
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  simp [vec, h1, h2]

/-- The evaluation of a coordinate. -/
noncomputable def ev (i : ℕ ⊕ ℕ) : PairSpace →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : ℕ ⊕ ℕ => ℂ) 2 i

theorem ev_apply (i : ℕ ⊕ ℕ) (f : PairSpace) : ev i f = f i := rfl

/-- The coordinate functionals. -/
noncomputable def coordFun (k : ℕ) : PairSpace →L[ℂ] ℂ :=
  if k % 2 = 0 then ev (Sum.inl (k / 2))
  else ev (Sum.inr (k / 2))
    - ∑ j ∈ range (k / 2 + 1), (wt (k / 2 - j) : ℂ) • ev (Sum.inl j)

theorem coordFun_even (n : ℕ) (x : PairSpace) : coordFun (2 * n) x = x (Sum.inl n) := by
  simp [coordFun, ev_apply]

theorem coordFun_odd (n : ℕ) (x : PairSpace) : coordFun (2 * n + 1) x
    = x (Sum.inr n) - ∑ j ∈ range (n + 1), (wt (n - j) : ℂ) * x (Sum.inl j) := by
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  simp [coordFun, h1, h2, ev_apply, sub_apply, _root_.sum_apply]

theorem coordFun_vec (i j : ℕ) : coordFun i (vec j) = if i = j then 1 else 0 := by
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' i <;> obtain ⟨n, hn | hn⟩ := Nat.even_or_odd' j <;>
    subst hm <;> subst hn
  · rw [coordFun_even, vec_even, lp.coeFn_add, Pi.add_apply, eVec_inl, tailVec_inl, add_zero]
    by_cases h : m = n <;> simp [h]
  · rw [coordFun_even, vec_odd, fVec_inl, ite_eq_right (by omega)]
  · rw [coordFun_odd, vec_even, ite_eq_right (by omega)]
    simp only [lp.coeFn_add, Pi.add_apply, eVec_inl, eVec_inr, tailVec_inl, tailVec_inr, add_zero,
      zero_add, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq']
    by_cases h : n ≤ m
    · rw [ite_eq_left h, ite_eq_left (mem_range.2 (by omega)), sub_self]
    · rw [ite_eq_right h, ite_eq_right (by rw [mem_range]; omega), sub_self]
  · rw [coordFun_odd, vec_odd]
    simp only [fVec_inl, fVec_inr, mul_zero, sum_const_zero, sub_zero]
    by_cases h : m = n <;> simp [h]

/-! ### Partial sums -/

/-- The partial sums of the expansion. -/
noncomputable def partialSum (n : ℕ) (x : PairSpace) : PairSpace :=
  ∑ k ∈ range n, coordFun k x • vec k

/-- The formula for the partial sums of even length: the truncation of `x` and a Hilbert-Schmidt
perturbation. -/
theorem partialSum_even (m : ℕ) (x : PairSpace) :
    partialSum (2 * m) x
      = (∑ n ∈ range m, (x (Sum.inl n) • eVec n + x (Sum.inr n) • fVec n))
        + ∑ n ∈ range m, x (Sum.inl n) • tailVec n (m - n) := by
  induction m with
  | zero => simp [partialSum]
  | succ m ih =>
    have e1 : partialSum (2 * (m + 1)) x = partialSum (2 * m) x + coordFun (2 * m) x • vec (2 * m)
        + coordFun (2 * m + 1) x • vec (2 * m + 1) := by
      rw [partialSum, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ]
      rfl
    have e2 : ∑ n ∈ range m, x (Sum.inl n) • tailVec n (m - n)
        = (∑ n ∈ range m, (wt (m - n) : ℂ) * x (Sum.inl n)) • fVec m
          + ∑ n ∈ range m, x (Sum.inl n) • tailVec n (m + 1 - n) := by
      rw [sum_smul, ← sum_add_distrib]
      refine sum_congr rfl fun n hn => ?_
      have hn' := mem_range.1 hn
      rw [tailVec_succ n (m - n), show n + (m - n) = m by omega,
        show m - n + 1 = m + 1 - n by omega, smul_add, smul_smul, mul_comm]
    rw [e1, ih, coordFun_even, coordFun_odd, vec_even, vec_odd, e2, tailVec_succ m 0,
      sum_range_succ (fun n => x (Sum.inl n) • eVec n + x (Sum.inr n) • fVec n),
      sum_range_succ (fun n => x (Sum.inl n) • tailVec n (m + 1 - n)),
      sum_range_succ (fun n => (wt (m - n) : ℂ) * x (Sum.inl n)), Nat.sub_self,
      show m + 1 - m = 0 + 1 by omega, add_zero]
    module

/-- The Hilbert-Schmidt constant. -/
noncomputable def hsConst : ℝ := ∑' d : ℕ, (d : ℝ) * wt d ^ 2

theorem norm_perturbation_le (m : ℕ) (x : PairSpace) :
    ‖∑ n ∈ range m, x (Sum.inl n) • tailVec n (m - n)‖ ≤ √hsConst * ‖x‖ := by
  have h1 : ‖∑ n ∈ range m, x (Sum.inl n) • tailVec n (m - n)‖
      ≤ ∑ n ∈ range m, ‖x (Sum.inl n)‖ * ‖tailVec n (m - n)‖ :=
    (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun n _ => norm_smul _ _))
  have h2 := sum_mul_sq_le_sq_mul_sq (range m) (fun n => ‖x (Sum.inl n)‖)
    fun n => ‖tailVec n (m - n)‖
  have h3 : ∑ n ∈ range m, ‖x (Sum.inl n)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have := sum_normSq_le x ((range m).map ⟨Sum.inl, Sum.inl_injective⟩)
    rwa [sum_map] at this
  have h4 : ∑ n ∈ range m, ‖tailVec n (m - n)‖ ^ 2 ≤ hsConst := by
    simp_rw [normSq_tailVec]; exact sum_tailSq_le m
  have h0 : 0 ≤ hsConst := tsum_nonneg fun d => by positivity
  refine h1.trans ?_
  refine le_of_sq_le_sq (h2.trans ?_) (by positivity)
  rw [mul_pow, Real.sq_sqrt h0, mul_comm hsConst]
  exact mul_le_mul h3 h4 (sum_nonneg fun _ _ => by positivity) (by positivity)

theorem norm_truncation_le (m : ℕ) (x : PairSpace) :
    ‖∑ n ∈ range m, (x (Sum.inl n) • eVec n + x (Sum.inr n) • fVec n)‖ ≤ ‖x‖ := by
  have e : ∑ n ∈ range m, (x (Sum.inl n) • eVec n + x (Sum.inr n) • fVec n)
      = ∑ i ∈ (range m).disjSum (range m), (lp.single 2 i (x i) : PairSpace) := by
    rw [sum_disjSum, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [eVec, fVec, ← lp.single_smul, ← lp.single_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  have h := lp.norm_sum_single (p := 2) (by norm_num) (fun i => x i) ((range m).disjSum (range m))
  have h' : ‖∑ i ∈ (range m).disjSum (range m), (lp.single 2 i (x i) : PairSpace)‖ ^ 2
      = ∑ i ∈ (range m).disjSum (range m), ‖x i‖ ^ 2 := by simpa using h
  rw [e]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [h']
  exact sum_normSq_le x _

/-- The partial sums are uniformly bounded. -/
theorem norm_partialSum_le (n : ℕ) (x : PairSpace) :
    ‖partialSum n x‖ ≤ (2 + √hsConst + √(tailSq 0)) * ‖x‖ := by
  have even : ∀ m, ‖partialSum (2 * m) x‖ ≤ (1 + √hsConst) * ‖x‖ := by
    intro m
    rw [partialSum_even]
    refine (norm_add_le _ _).trans ?_
    linarith [norm_truncation_le m x, norm_perturbation_le m x]
  have h0 : 0 ≤ √(tailSq 0) * ‖x‖ := by positivity
  have hx := norm_nonneg x
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' n <;> subst hm
  · linarith [even m]
  · have e : partialSum (2 * m + 1) x = partialSum (2 * m) x + x (Sum.inl m) • vec (2 * m) := by
      rw [partialSum, sum_range_succ, coordFun_even]; rfl
    have h1 : ‖x (Sum.inl m)‖ ≤ ‖x‖ := lp.norm_apply_le_norm (by norm_num) x _
    have h2 : ‖vec (2 * m)‖ ≤ 1 + √(tailSq 0) := by
      rw [vec_even]
      refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
      · rw [eVec, lp.norm_single (by norm_num), norm_one]
      · rw [← normSq_tailVec m 0, Real.sqrt_sq (norm_nonneg _)]
    have h3 := mul_le_mul h1 h2 (norm_nonneg _) hx
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    linarith [even m]

theorem partialSum_vec {n j : ℕ} (h : j < n) : partialSum n (vec j) = vec j := by
  simp [partialSum, coordFun_vec, h]

theorem partialSum_add (n : ℕ) (x z : PairSpace) :
    partialSum n (x + z) = partialSum n x + partialSum n z := by
  simp [partialSum, add_smul, sum_add_distrib]

theorem partialSum_smul (n : ℕ) (c : ℂ) (x : PairSpace) :
    partialSum n (c • x) = c • partialSum n x := by
  simp [partialSum, mul_smul, smul_sum]

theorem dense_span_vec : Dense (Submodule.span ℂ (Set.range vec) : Set PairSpace) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro z hz
  have h0 : ∀ k, ⟪vec k, z⟫_ℂ = 0 := fun k =>
    (Submodule.mem_orthogonal _ _).1 hz _ (Submodule.subset_span ⟨k, rfl⟩)
  have hr : ∀ n, z (Sum.inr n) = 0 := fun n => by
    have h := h0 (2 * n + 1)
    rw [vec_odd, fVec, lp.inner_single_left] at h
    simpa using h
  have hl : ∀ n, z (Sum.inl n) = 0 := fun n => by
    have h := h0 (2 * n)
    have ht : ⟪tailVec n 0, z⟫_ℂ = 0 := by
      rw [lp.inner_eq_tsum]
      refine (tsum_congr fun i => ?_).trans tsum_zero
      rcases i with p | i
      · rw [tailVec_inl, inner_zero_left]
      · rw [hr, inner_zero_right]
    rw [vec_even, inner_add_left, ht, add_zero, eVec, lp.inner_single_left] at h
    simpa using h
  apply lp.ext
  funext i
  rcases i with p | i
  · rw [hl]; rfl
  · rw [hr]; rfl

theorem tendsto_partialSum (x : PairSpace) :
    Tendsto (fun n => partialSum n x) atTop (𝓝 x) := by
  set K := 2 + √hsConst + √(tailSq 0) with hK
  have hK0 : 0 < K := by positivity
  have hspan : ∀ z ∈ Submodule.span ℂ (Set.range vec), ∃ N, ∀ n ≥ N, partialSum n z = z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      exact ⟨j + 1, fun n hn => partialSum_vec hn⟩
    | zero => exact ⟨0, fun n _ => by simp [partialSum]⟩
    | add u v _ _ hu hv =>
      obtain ⟨N, hN⟩ := hu
      obtain ⟨M, hM⟩ := hv
      exact ⟨max N M, fun n hn => by
        rw [partialSum_add, hN n (le_trans (le_max_left _ _) hn),
          hM n (le_trans (le_max_right _ _) hn)]⟩
    | smul c u _ hu =>
      obtain ⟨N, hN⟩ := hu
      exact ⟨N, fun n hn => by rw [partialSum_smul, hN n hn]⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨z, hz, hxz⟩ := dense_span_vec.exists_dist_lt x (show 0 < ε / (K + 1) by positivity)
  obtain ⟨N, hN⟩ := hspan z hz
  refine ⟨N, fun n hn => ?_⟩
  have e : partialSum n x - x = partialSum n (x - z) - (x - z) := by
    have h := partialSum_add n (x - z) z
    rw [sub_add_cancel, hN n hn] at h
    rw [h]; abel
  rw [dist_eq_norm, e]
  rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at hxz
  calc ‖partialSum n (x - z) - (x - z)‖ ≤ K * ‖x - z‖ + ‖x - z‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_partialSum_le n _) _)
    _ = ‖x - z‖ * (K + 1) := by ring
    _ < ε := hxz

/-- The Schauder basis formed by the vectors `vec k`. -/
noncomputable def pairBasis : SchauderBasis ℂ PairSpace where
  basis := vec
  coord := coordFun
  ortho i j := by
    rw [coordFun_vec, single_apply_nat]
  expansion x := by
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
    exact tendsto_partialSum x

/-- The basis `pairBasis` is conditional. -/
theorem pairBasis_conditional : ¬ IsUnconditional pairBasis := by
  intro h
  obtain ⟨C, hC⟩ := h.exists_norm_sum_le
  -- the sums of the vectors of even index
  have key : ∀ N : ℕ, ∑ i ∈ range N, (∑ d ∈ range (i + 1), wt d) ^ 2 ≤ C ^ 2 * N := by
    intro N
    set u : PairSpace := ∑ n ∈ range N, eVec n with hu
    have hnorm : ‖u‖ ^ 2 = N := by
      have h1 := lp.norm_sum_single (p := 2) (E := fun _ : ℕ ⊕ ℕ => ℂ) (by norm_num) (fun _ => 1)
        ((range N).map ⟨Sum.inl, Sum.inl_injective⟩)
      rw [sum_map] at h1
      simpa [hu, eVec] using h1
    have hcoord : ∀ n ∈ range N, coordFun (2 * n) u = 1 := by
      intro n hn
      rw [coordFun_even, hu, lp.coeFn_sum, Finset.sum_apply]
      simp only [eVec_inl]
      rw [sum_ite_eq, ite_eq_left hn]
    have h2 := hC ((range N).map ⟨fun n => 2 * n, fun a b h => by simpa using h⟩) u
    rw [sum_map] at h2
    have h3 : ∑ n ∈ range N, vec (2 * n)
        = ∑ n ∈ range N, pairBasis.coord (2 * n) u • pairBasis (2 * n) :=
      sum_congr rfl fun n hn => by
        change vec (2 * n) = coordFun (2 * n) u • vec (2 * n)
        rw [hcoord n hn, one_smul]
    have h2' : ‖∑ n ∈ range N, vec (2 * n)‖ ≤ C * ‖u‖ := by rw [h3]; exact h2
    have h4 := sum_normSq_le (∑ n ∈ range N, vec (2 * n))
      ((range N).map ⟨Sum.inr, Sum.inr_injective⟩)
    rw [sum_map] at h4
    change ∑ i ∈ range N, ‖(∑ n ∈ range N, vec (2 * n)) (Sum.inr i)‖ ^ 2 ≤ _ at h4
    have h5 : ∀ i ∈ range N, ‖(∑ n ∈ range N, vec (2 * n)) (Sum.inr i)‖ ^ 2
        = (∑ d ∈ range (i + 1), wt d) ^ 2 := by
      intro i hi
      have hi' := mem_range.1 hi
      have e : (∑ n ∈ range N, vec (2 * n)) (Sum.inr i)
          = ((∑ d ∈ range (i + 1), wt d : ℝ) : ℂ) := by
        rw [lp.coeFn_sum, Finset.sum_apply]
        simp only [vec_even, lp.coeFn_add, Pi.add_apply, eVec_inr, tailVec_inr, zero_add, add_zero]
        rw [← sum_filter]
        have hf : (range N).filter (fun n => n ≤ i) = range (i + 1) := by
          ext n; simp only [mem_filter, mem_range]; omega
        rw [hf, ← sum_range_reflect wt (i + 1)]
        push_cast
        exact sum_congr rfl fun n _ => rfl
      rw [e, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [sum_congr rfl h5] at h4
    refine h4.trans ((pow_le_pow_left₀ (norm_nonneg _) h2' 2).trans (le_of_eq ?_))
    rw [mul_pow, hnorm]
  have hinf := (not_summable_iff_tendsto_nat_atTop_of_nonneg wt_nonneg).1 not_summable_wt
  obtain ⟨m, hm⟩ := (eventually_atTop.1 (hinf.eventually_ge_atTop (2 * |C| + 1)))
  have h1 := key (2 * (m + 1))
  have h2 : ((m + 1 : ℕ) : ℝ) * (2 * |C| + 1) ^ 2
      ≤ ∑ i ∈ range (2 * (m + 1)), (∑ d ∈ range (i + 1), wt d) ^ 2 := by
    rw [show 2 * (m + 1) = m + 1 + (m + 1) by ring, sum_range_add]
    refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => by positivity) ?_
    calc ((m + 1 : ℕ) : ℝ) * (2 * |C| + 1) ^ 2 = ∑ _i ∈ range (m + 1), (2 * |C| + 1) ^ 2 := by simp
      _ ≤ _ := sum_le_sum fun i _ => pow_le_pow_left₀ (by positivity) (hm _ (by omega)) 2
  have h3 := h2.trans h1
  have hpos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  push_cast at h3 hpos
  have h4 : (2 * |C| + 1) ^ 2 ≤ 2 * C ^ 2 := by
    refine le_of_mul_le_mul_left (h3.trans (le_of_eq ?_)) hpos
    ring
  nlinarith [abs_nonneg C, sq_abs C]

/-- **Existence.** On the separable Hilbert space `ℓ²(ℕ ⊕ ℕ)` there is a bounded injective operator
`A` with dense range which generates a bounded semigroup, and whose inverse has no extension that
generates a strongly continuous semigroup; the operator `A_cc` with the conjugate eigenvalues and
the same eigenvectors has the same properties. -/
theorem exists_both_inverses_fail :
    ∃ (b : SchauderBasis ℂ PairSpace) (A Acc : PairSpace →L[ℂ] PairSpace),
      (∀ k, A (b k) = (-1 + Complex.I * y k)⁻¹ • b k) ∧
      (∀ k, Acc (b k) = (starRingEnd ℂ) (-1 + Complex.I * y k)⁻¹ • b k) ∧
      (Function.Injective A ∧ DenseRange A) ∧ (Function.Injective Acc ∧ DenseRange Acc) ∧
      (∃ C, ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp ((t : ℂ) • A)‖ ≤ C ∧
        ‖NormedSpace.exp ((t : ℂ) • Acc)‖ ≤ C) ∧
      (¬ ∃ S : ℝ → PairSpace →L[ℂ] PairSpace,
        IsC0Semigroup S ∧ inverseGraph A ⊆ generatorGraph S) ∧
      ¬ ∃ S : ℝ → PairSpace →L[ℂ] PairSpace,
        IsC0Semigroup S ∧ inverseGraph Acc ⊆ generatorGraph S := by
  obtain ⟨A, Acc, h⟩ := both_inverses_fail pairBasis pairBasis_conditional
  exact ⟨pairBasis, A, Acc, h⟩

end DualInverseAndGurariiJames
