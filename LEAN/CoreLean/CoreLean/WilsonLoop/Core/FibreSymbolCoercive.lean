import CoreLean.WilsonLoop.Core.FibreSymbolUnique
import CoreLean.WilsonLoop.Core.TorusSymbol
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormSchur
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochCoercive
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.EndRingInverse

/-!
# Symbols continuous on the whole torus, and the symbols of coercive operators

Supplement `S-sec:symbols` ("Symbols") and `S-lem:coercive-step`: "the forms `C^{(j)}(1)^{-1}` are
invertible on the whole torus by Lemma `S-lem:coercive-step`" (the proof of
`S-prop:one-loop-window`), and their inverses have bounded symbols.  A periodic fibre symbol
(`HasFibreSymbol`, `MomentumPeriodic`) is a symbol of the fibres on the labels of the tori, with
the singular set `S` of the labels, when it is continuous off `p ≡ 0` if `0 ∈ S`
(`HasFibreSymbol.isTorusSymbolAlong_of_continuousOn`); a continuous one has no singular point
(`HasFibreSymbol.isTorusSymbolAlong_of_continuous`, the singular set `∅`).

If the operators `T_m` of the real `ℓ²` fields of the tori are coercive uniformly in `m`,
`r ‖f‖² ≤ ⟪f, T_m f⟫`, and their complex extensions commute with the translations, then the fibres
of the extensions are coercive with the same constant
(`Representation.mul_re_sesqExtend_le_re_sesqExtend_blochFibre_extend`); coercivity is a closed
condition, so it passes to a continuous periodic symbol `s` of the extensions at every momentum
(`HasFibreSymbol.apply_mem_of_isClosed`):
`HasFibreSymbol.mul_re_sesqExtend_le_re_sesqExtend_apply`.  So `s(p)` is invertible at every
momentum (`HasFibreSymbol.isUnit_of_coercive`), the extensions of the inverses `T_m⁻¹` have the
symbol `s(p)⁻¹` (`HasFibreSymbol.ringInverse_extend_of_coercive`), and this symbol is continuous on
the whole torus (`HasFibreSymbol.continuous_ringInverse_of_coercive`), the inverse being
continuous at the invertible endomorphisms (`Module.End.continuousAt_ringInverse`).  These are
the inverses of the operators of the old sequence at `U = 1` (Supplement `S-sec:symbols`,
"inverses ... are taken fibrewise"), which are coercive on the whole torus, constant fields
included.

## Main statements

* `HasFibreSymbol.isTorusSymbolAlong_of_continuousOn`: a periodic fibre symbol is a symbol on the
  labels, for any singular set.
* `HasFibreSymbol.isTorusSymbolAlong_of_continuous`: a continuous periodic fibre symbol is a
  symbol on the labels, with no singular point.
* `HasFibreSymbol.mul_re_sesqExtend_le_re_sesqExtend_apply`: the symbol of uniformly coercive
  operators is coercive at every momentum.
* `HasFibreSymbol.isUnit_of_coercive`, `HasFibreSymbol.ringInverse_extend_of_coercive`,
  `HasFibreSymbol.continuous_ringInverse_of_coercive`: it is invertible, and its inverse is a
  continuous symbol of the inverses.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-lem:coercive-step`,
  the proof of `S-prop:one-loop-window`.
-/

open Filter Representation AddAction
open scoped Real RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

open EuclideanSpace

/-! ### Symbols with no singular point -/

section Continuous

variable {α : Type*} {l : Filter α} {d : ℕ} {K : α → ℕ} [∀ a, NeZero (K a)]
  {D D' V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {X Y : α → Type*} [∀ a, AddAction (Fin d → ZMod (K a)) (X a)]
  [∀ a, AddAction (Fin d → ZMod (K a)) (Y a)]
  {c : ∀ a, FundamentalChart (Fin d → ZMod (K a)) D (X a)}
  {c' : ∀ a, FundamentalChart (Fin d → ZMod (K a)) D' (Y a)}

/-- **A periodic fibre symbol is a symbol on the labels**: if the fibres of `T_a` at the plane
waves are `s` at the momenta of the labels (`HasFibreSymbol`), with `s` periodic, then `s(p')` is
the symbol of their fibres at the plane waves of `q'`, with any set `S` of singular labels for
which `s` is continuous off `p' ≡ 0` when `0 ∈ S`, and everywhere when `0 ∉ S`: the regular set
of `S` lies in `{p' ≢ 0}` when `0 ∈ S` (the term `k = 0`). -/
theorem HasFibreSymbol.isTorusSymbolAlong_of_continuousOn
    [TopologicalSpace ((D → V) →ₗ[ℂ] (D' → W))] {T : ∀ a, (X a → V) →ₗ[ℂ] (Y a → W)}
    {s : EuclideanSpace ℝ (Fin d) → (D → V) →ₗ[ℂ] (D' → W)} (h : HasFibreSymbol l c c' T s)
    (hsp : MomentumPeriodic s) (S : Finset ℤ)
    (hs : ContinuousOn s {p | 0 ∈ S → 0 < momentumDist p}) :
    IsTorusSymbolAlong l K S (fun a q' _ ↦ blochFibre (c a) (c' a) (planeWave q') (T a))
      fun p' _ ↦ s p' where
  periodic_left ℓ hℓ p' _ := hsp.apply_add hℓ p'
  periodic_right _ _ _ _ := rfl
  continuousOn := hs.comp continuous_fst.continuousOn fun x hx h0 ↦ by
    simpa using hx.2 0 h0
  eventually_apply_torusMomentum := by
    filter_upwards [h] with a ha q _ q' _
    exact (ha q').symm

/-- **A continuous periodic fibre symbol is a symbol on the labels with no singular point**
(`HasFibreSymbol.isTorusSymbolAlong_of_continuousOn` at `S = ∅`). -/
theorem HasFibreSymbol.isTorusSymbolAlong_of_continuous
    [TopologicalSpace ((D → V) →ₗ[ℂ] (D' → W))] {T : ∀ a, (X a → V) →ₗ[ℂ] (Y a → W)}
    {s : EuclideanSpace ℝ (Fin d) → (D → V) →ₗ[ℂ] (D' → W)} (h : HasFibreSymbol l c c' T s)
    (hs : Continuous s) (hsp : MomentumPeriodic s) :
    IsTorusSymbolAlong l K ∅ (fun a q' _ ↦ blochFibre (c a) (c' a) (planeWave q') (T a))
      fun p' _ ↦ s p' :=
  h.isTorusSymbolAlong_of_continuousOn hsp ∅ hs.continuousOn

end Continuous

/-! ### The symbols of coercive operators -/

/- The cell `D` is finite: `[Finite D]`, except in the statements whose type involves the inner
product of `PiLp 2 (D → E)`, which take `[Fintype D]` (Mathlib's convention). -/

section Coercive

variable {α : Type*} {l : Filter α} {d : ℕ} {K : α → ℕ} [∀ a, NeZero (K a)]
  {D E V : Type*} [Finite D] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [AddCommGroup V]
  [Module ℂ V] (e : RealForm E V)
  {X : α → Type*} [∀ a, Fintype (X a)] [∀ a, AddAction (Fin d → ZMod (K a)) (X a)]
  {c : ∀ a, FundamentalChart (Fin d → ZMod (K a)) D (X a)}
  [TopologicalSpace (Module.End ℂ (D → V))] [IsModuleTopology ℂ (Module.End ℂ (D → V))]
  {T : ∀ a, Module.End ℝ (PiLp 2 fun _ : X a ↦ E)}
  {s : EuclideanSpace ℝ (Fin d) → Module.End ℂ (D → V)}

omit [Finite D] in
/-- **The symbol of uniformly coercive operators is coercive at every momentum** (Supplement
`S-lem:coercive-step`; the proof of `S-prop:one-loop-window`: "the forms `C^{(j)}(1)^{-1}` are
invertible on the whole torus by Lemma `S-lem:coercive-step`"): if the
real operators `T_a` of `PiLp 2 (X_a → E)` are eventually coercive with the constant `r`,
`r ‖f‖² ≤ ⟪f, T_a f⟫`, their complex extensions commute with the translations, and these have the
continuous periodic symbol `s`, then `r b(v, v) ≤ Re b(s(p) v, v)` at every momentum `p` for the
extended inner product `b` of `PiLp 2 (D → E)`.  The fibres are coercive
(`Representation.mul_re_sesqExtend_le_re_sesqExtend_blochFibre_extend`), a closed condition which
passes to the symbol (`HasFibreSymbol.apply_mem_of_isClosed`). -/
theorem HasFibreSymbol.mul_re_sesqExtend_le_re_sesqExtend_apply [Fintype D] [l.NeBot]
    (hK : Tendsto K l atTop)
    (h : HasFibreSymbol l c c (fun a ↦ (RealForm.piLp (fun _ : X a ↦ e) 2).extend (T a)) s)
    (hs : Continuous s) (hsp : MomentumPeriodic s)
    (hT : ∀ᶠ a in l, (translation ℂ V (Fin d → ZMod (K a)) (X a)).IsIntertwiningMap
      (translation ℂ V (Fin d → ZMod (K a)) (X a))
      ((RealForm.piLp (fun _ : X a ↦ e) 2).extend (T a)))
    {r : ℝ} (hr : ∀ᶠ a in l, ∀ f, r * ‖f‖ ^ 2 ≤ ⟪f, T a f⟫) (p : EuclideanSpace ℝ (Fin d))
    (v : D → V) :
    r * ((RealForm.piLp (fun _ : D ↦ e) 2).sesqExtend (innerₗ (PiLp 2 fun _ : D ↦ E)) v v).re ≤
      ((RealForm.piLp (fun _ : D ↦ e) 2).sesqExtend (innerₗ (PiLp 2 fun _ : D ↦ E))
        (s p v) v).re := by
  set b := (RealForm.piLp (fun _ : D ↦ e) 2).sesqExtend (innerₗ (PiLp 2 fun _ : D ↦ E))
  -- the coercive operators of the cell, a closed set
  have hC : IsClosed {A : Module.End ℂ (D → V) | ∀ w, r * (b w w).re ≤ (b (A w) w).re} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun w ↦ isClosed_le continuous_const <| Complex.continuous_re.comp
      (IsModuleTopology.continuous_of_linearMap (b.flip w ∘ₗ LinearMap.applyₗ w))
  refine h.apply_mem_of_isClosed hK hs hsp hC ?_ p v
  filter_upwards [hT, hr] with a hTa hra q
  exact mul_re_sesqExtend_le_re_sesqExtend_blochFibre_extend (c a) e hTa hra _

/-- **The symbol of uniformly coercive operators is invertible at every momentum**
(`HasFibreSymbol.mul_re_sesqExtend_le_re_sesqExtend_apply`,
`RealForm.isUnit_of_mul_re_sesqExtend_le`). -/
theorem HasFibreSymbol.isUnit_of_coercive [FiniteDimensional ℝ E] [l.NeBot]
    (hK : Tendsto K l atTop)
    (h : HasFibreSymbol l c c (fun a ↦ (RealForm.piLp (fun _ : X a ↦ e) 2).extend (T a)) s)
    (hs : Continuous s) (hsp : MomentumPeriodic s)
    (hT : ∀ᶠ a in l, (translation ℂ V (Fin d → ZMod (K a)) (X a)).IsIntertwiningMap
      (translation ℂ V (Fin d → ZMod (K a)) (X a))
      ((RealForm.piLp (fun _ : X a ↦ e) 2).extend (T a)))
    {r : ℝ} (hr0 : 0 < r) (hr : ∀ᶠ a in l, ∀ f, r * ‖f‖ ^ 2 ≤ ⟪f, T a f⟫)
    (p : EuclideanSpace ℝ (Fin d)) : IsUnit (s p) :=
  have := Fintype.ofFinite D
  (RealForm.piLp (fun _ : D ↦ e) 2).isUnit_of_mul_re_sesqExtend_le hr0
    (h.mul_re_sesqExtend_le_re_sesqExtend_apply e hK hs hsp hT hr p)

omit [Finite D] [TopologicalSpace (Module.End ℂ (D → V))]
  [IsModuleTopology ℂ (Module.End ℂ (D → V))] in
/-- **The inverses of uniformly coercive operators have the inverse symbol** (Supplement
`S-sec:symbols`, "inverses ... are taken fibrewise"): under the hypotheses of
`HasFibreSymbol.mul_re_sesqExtend_le_re_sesqExtend_apply` with `r > 0`, the complex extensions of
the inverses `T_a⁻¹` have the symbol `s(p)⁻¹`.  The extensions are coercive, hence invertible
(`RealForm.isUnit_of_mul_re_sesqExtend_le`), the extension of the inverse is the inverse of the
extension (`RealForm.extend_ringInverse`), and the fibres of the inverse are the inverses of the
fibres (`HasFibreSymbol.ringInverse`). -/
theorem HasFibreSymbol.ringInverse_extend_of_coercive [FiniteDimensional ℝ E]
    (h : HasFibreSymbol l c c (fun a ↦ (RealForm.piLp (fun _ : X a ↦ e) 2).extend (T a)) s)
    (hT : ∀ᶠ a in l, (translation ℂ V (Fin d → ZMod (K a)) (X a)).IsIntertwiningMap
      (translation ℂ V (Fin d → ZMod (K a)) (X a))
      ((RealForm.piLp (fun _ : X a ↦ e) 2).extend (T a)))
    {r : ℝ} (hr0 : 0 < r) (hr : ∀ᶠ a in l, ∀ f, r * ‖f‖ ^ 2 ≤ ⟪f, T a f⟫) :
    HasFibreSymbol l c c
      (fun a ↦ (RealForm.piLp (fun _ : X a ↦ e) 2).extend (Ring.inverse (T a)))
      fun p ↦ Ring.inverse (s p) := by
  have hU : ∀ᶠ a in l, IsUnit ((RealForm.piLp (fun _ : X a ↦ e) 2).extend (T a)) := by
    filter_upwards [hr] with a ha
    exact (RealForm.piLp (fun _ : X a ↦ e) 2).isUnit_of_mul_re_sesqExtend_le hr0
      ((RealForm.piLp (fun _ : X a ↦ e) 2).mul_re_sesqExtend_le_re_sesqExtend_extend ha)
  simpa only [RealForm.extend_ringInverse] using h.ringInverse hT hU

/-- **The inverse symbol of uniformly coercive operators is continuous on the whole torus**: the
symbol is invertible at every momentum (`HasFibreSymbol.isUnit_of_coercive`), and the inverse is
continuous at the invertible endomorphisms (`ContinuousOn.moduleEnd_ringInverse`). -/
theorem HasFibreSymbol.continuous_ringInverse_of_coercive [FiniteDimensional ℝ E]
    [FiniteDimensional ℂ V] [l.NeBot] (hK : Tendsto K l atTop)
    (h : HasFibreSymbol l c c (fun a ↦ (RealForm.piLp (fun _ : X a ↦ e) 2).extend (T a)) s)
    (hs : Continuous s) (hsp : MomentumPeriodic s)
    (hT : ∀ᶠ a in l, (translation ℂ V (Fin d → ZMod (K a)) (X a)).IsIntertwiningMap
      (translation ℂ V (Fin d → ZMod (K a)) (X a))
      ((RealForm.piLp (fun _ : X a ↦ e) 2).extend (T a)))
    {r : ℝ} (hr0 : 0 < r) (hr : ∀ᶠ a in l, ∀ f, r * ‖f‖ ^ 2 ≤ ⟪f, T a f⟫) :
    Continuous fun p ↦ Ring.inverse (s p) :=
  continuousOn_univ.1 <| hs.continuousOn.moduleEnd_ringInverse fun p _ ↦
    h.isUnit_of_coercive e hK hs hsp hT hr0 hr p

end Coercive

end CoreLean.WilsonLoop
