import Mathlib

/-!
# Strongly continuous semigroups and their generators

The definitions of a strongly continuous semigroup and of the graph of its generator, and the action
of a semigroup on an eigenvector of its generator. These definitions and
`semigroup_eigenvector` are taken from the author's repository
`hilbert-inverse-generator-and-cayley-kreiss-lean`.
-/

namespace DualInverseAndGurariiJames

open Filter Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A strongly continuous one-parameter semigroup of bounded operators (only the values at
`t ≥ 0` are relevant). -/
structure IsC0Semigroup (S : ℝ → X →L[ℂ] X) : Prop where
  zero : S 0 = 1
  add : ∀ s t, 0 ≤ s → 0 ≤ t → S (s + t) = S s * S t
  cont : ∀ x, ContinuousOn (fun t => S t x) (Set.Ici 0)

/-- The graph of the infinitesimal generator: the pairs `(x, z)` for which `t ↦ S t x` has right
derivative `z` at `0`. -/
def generatorGraph (S : ℝ → X →L[ℂ] X) : Set (X × X) :=
  {p | HasDerivWithinAt (fun t => S t p.1) p.2 (Set.Ici 0) 0}

/-- The graph of the inverse of an operator `B`, with domain the range of `B`. -/
def inverseGraph (B : X →L[ℂ] X) : Set (X × X) := {p | B p.2 = p.1}

/-- On an eigenvector of the generator the semigroup acts by the scalar exponential. -/
theorem semigroup_eigenvector {S : ℝ → X →L[ℂ] X} (hS : IsC0Semigroup S) {x : X} {c : ℂ}
    (hx : (x, c • x) ∈ generatorGraph S) {t : ℝ} (ht : 0 ≤ t) :
    S t x = Complex.exp (t * c) • x := by
  have hx' : HasDerivWithinAt (fun h => S h x) (c • x) (Set.Ici 0) 0 := hx
  have der : ∀ s, 0 ≤ s → HasDerivWithinAt (fun h => S h x) (c • S s x) (Set.Ici s) s := by
    intro s hs
    have inner : HasDerivWithinAt (fun h : ℝ => h - s) 1 (Set.Ici s) s :=
      ((hasDerivAt_id s).sub_const s).hasDerivWithinAt
    have hx0 : HasDerivWithinAt (fun h => S h x) (c • x) (Set.Ici 0) (s - s) := by
      rwa [sub_self]
    have comp := HasDerivWithinAt.scomp (h := fun r : ℝ => r - s) s hx0 inner
      (fun r hr => Set.mem_Ici.2 (sub_nonneg.2 (Set.mem_Ici.1 hr)))
    have lin := HasFDerivAt.comp_hasDerivWithinAt
      (f := (fun h => S h x) ∘ fun r : ℝ => r - s) s
      (((S s).restrictScalars ℝ).hasFDerivAt) comp
    have e : (S s).restrictScalars ℝ ((1 : ℝ) • c • x) = c • S s x := by simp
    rw [e] at lin
    refine lin.congr (fun h hh => ?_) ?_
    · have := hS.add s (h - s) hs (sub_nonneg.2 hh)
      rw [add_sub_cancel] at this
      simp [this]
    · simp [hS.zero]
  have hexp : ∀ s : ℝ, HasDerivAt (fun h : ℝ => Complex.exp (-(h * c)))
      (-c * Complex.exp (-(s * c))) s := by
    intro s
    have a0 : HasDerivAt (fun h : ℝ => (h : ℂ) * c) c s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const c
    have a : HasDerivAt (fun h : ℝ => -((h : ℂ) * c)) (-c) s := a0.neg
    simpa [mul_comm] using a.cexp
  have hconst := constant_of_has_deriv_right_zero (a := (0 : ℝ)) (b := t)
    (f := fun h : ℝ => Complex.exp (-(h * c)) • S h x) ?_ ?_ t ⟨ht, le_rfl⟩
  · simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_smul, hS.zero,
      one_apply_eq_self] at hconst
    calc S t x = Complex.exp (t * c) • (Complex.exp (-(t * c)) • S t x) := by
          rw [smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
      _ = Complex.exp (t * c) • x := by rw [hconst]
  · refine ContinuousOn.smul ?_ ((hS.cont x).mono fun s hs => hs.1)
    exact Continuous.continuousOn (by fun_prop)
  · intro s hs
    have h := (hexp s).hasDerivWithinAt (s := Set.Ici s) |>.smul (der s hs.1)
    have e : Complex.exp (-(s * c)) • c • S s x + (-c * Complex.exp (-(s * c))) • S s x = 0 := by
      rw [smul_smul, ← add_smul, show Complex.exp (-(s * c)) * c + -c * Complex.exp (-(s * c)) = 0
        by ring, zero_smul]
    rwa [e] at h

/-- A strongly continuous semigroup on a Banach space is bounded on compact time intervals. -/
theorem semigroup_locally_bounded [CompleteSpace X] {S : ℝ → X →L[ℂ] X} (hS : IsC0Semigroup S)
    (T : ℝ) : ∃ M, ∀ t ∈ Set.Icc 0 T, ‖S t‖ ≤ M := by
  have h : ∀ x, ∃ C, ∀ i : Set.Icc (0 : ℝ) T, ‖S i x‖ ≤ C := fun x => by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hS.cont x).mono (fun t (ht : t ∈ Set.Icc 0 T) => ht.1))
    exact ⟨C, fun i => hC i i.2⟩
  obtain ⟨M, hM⟩ := banach_steinhaus h
  exact ⟨M, fun t ht => hM ⟨t, ht⟩⟩

/-- The exponential of a bounded operator acts on an eigenvector by the scalar exponential. -/
theorem exp_apply_eigenvector [CompleteSpace X] {B : X →L[ℂ] X} {x : X} {c : ℂ}
    (h : B x = c • x) : NormedSpace.exp B x = Complex.exp c • x := by
  have hp : ∀ n : ℕ, (B ^ n) x = c ^ n • x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; simp [h, ih, smul_smul, pow_succ, mul_comm]
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B).mapL
    (ContinuousLinearMap.apply ℂ X x)
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) c).smul_const x
  simp only [ContinuousLinearMap.apply_apply, smul_apply, hp] at h1
  rw [← Complex.exp_eq_exp_ℂ] at h2
  refine h1.unique (h2.congr_fun ?_)
  intro n
  simp [smul_smul]

/-- A bounded operator `B` generates the semigroup `t ↦ exp (t B)`. -/
theorem isC0Semigroup_exp [CompleteSpace X] (B : X →L[ℂ] X) :
    IsC0Semigroup (fun t : ℝ => NormedSpace.exp ((t : ℂ) • B)) where
  zero := by simp
  add s t _ _ := by
    have : ((s + t : ℝ) : ℂ) • B = (s : ℂ) • B + (t : ℂ) • B := by push_cast; rw [add_smul]
    rw [this]
    let _ : NormedAlgebra ℚ (X →L[ℂ] X) := NormedAlgebra.restrictScalars ℚ ℂ (X →L[ℂ] X)
    exact NormedSpace.exp_add_of_commute (((Commute.refl B).smul_left _).smul_right _)
  cont x := by
    let _ : NormedAlgebra ℚ (X →L[ℂ] X) := NormedAlgebra.restrictScalars ℚ ℂ (X →L[ℂ] X)
    have : Continuous fun t : ℝ => NormedSpace.exp ((t : ℂ) • B) :=
      NormedSpace.exp_continuous.comp (by fun_prop)
    exact (this.clm_apply continuous_const).continuousOn

/-- The generator of `t ↦ exp (t B)` is `B`, with domain the whole space. -/
theorem generatorGraph_exp [CompleteSpace X] (B : X →L[ℂ] X) :
    generatorGraph (fun t : ℝ => NormedSpace.exp ((t : ℂ) • B)) = {p | B p.1 = p.2} := by
  have key : ∀ x, HasDerivWithinAt (fun t : ℝ => NormedSpace.exp ((t : ℂ) • B) x) (B x)
      (Set.Ici 0) 0 := by
    intro x
    have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) B (0 : ℝ)
    have h2 := (((ContinuousLinearMap.apply ℂ X x).restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt
      (0 : ℝ) h
    have h3 := h2.hasDerivWithinAt (s := Set.Ici 0)
    simpa [Function.comp_def, NormedSpace.exp_zero] using h3
  ext ⟨x, z⟩
  constructor
  · intro h
    exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ (key x) h
  · intro h
    have h' : B x = z := h
    subst h'
    exact key x

end DualInverseAndGurariiJames
