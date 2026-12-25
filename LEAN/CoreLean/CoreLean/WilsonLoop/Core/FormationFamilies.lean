module

public import CoreLean.HoloOsgood5
public import CoreLean.WilsonLoop.Core.FinerSecondOrder

/-!
# Formations: holomorphic families on connected domains meeting the real points

A complex argument of a term of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) comes with the
*formation* of its pair (the paragraph "Continuation along a formation" after `def:derived-terms`):
"We form the pair holomorphically on a connected open set `D ⊂ ℂ^m` meeting `ℝ^m`, with real
arguments on `D ∩ ℝ^m`. […] Restrictions, holomorphic substitutions and simultaneous `G`-transforms
retain the original family. At real arguments the value is independent of the formation and we may
take the constant family. Holomorphic prescriptions which agree at real parameters agree throughout
by the identity theorem."

This file sets up the parameter domains of the formations and their maps, for any finite index type
`ι` in place of `Fin m`, and proves the identity theorem which the continuation uses.  The families
of the pairs of the constructions are in `Core/EvaluationFamilies.lean`.

## Main definitions

* `CoreLean.WilsonLoop.FormationDomain ι`: a connected open set of `ℂ^ι` meeting the real points
  `{z | star z = z}`.
* `CoreLean.WilsonLoop.FormationMap F' F`: a holomorphic substitution of the parameters, from a
  formation domain `F'` into `F`, real at the real points.
* `CoreLean.WilsonLoop.IsFormationFamily e S F φ`: a map `φ` from `F` to a set `P` is holomorphic
  through the embedding `e : P → E` and takes its values in `S` (the real points of `P`) at the real
  points of `F`.

## Main statements

* `CoreLean.WilsonLoop.eq_zero_of_real_points_of_convex`: a holomorphic map on an open convex set
  of `ℂ^ι` which is invariant under the conjugation and vanishes at its real points vanishes
  (upstream's `eq_zero_of_real_points`, for maps with values in a normed space).
* `CoreLean.WilsonLoop.FormationDomain.eqOn_of_analyticOnNhd`,
  `CoreLean.WilsonLoop.FormationDomain.eqOn_of_differentiableOn`: **the identity theorem** on a
  formation domain: two holomorphic maps which agree at the real points agree on the domain.
* `CoreLean.WilsonLoop.IsFormationFamily.comp`: substitutions retain the families;
  `CoreLean.WilsonLoop.isFormationFamily_const`: the constant family at a real point.

## Implementation notes

* The domain is asked to be preconnected; it is connected, since it meets the real points.
* Holomorphy is complex differentiability on the open domain (`DifferentiableOn ℂ`), as in
  `PolydiscFamily.IsHolomorphic`; it gives analyticity by upstream's
  `HoloOsgood.analyticOnNhd_of_differentiableOn`.
* The identity theorem rests on upstream's `eq_zero_of_real_points` (`Core/FinerSecondOrder.lean`,
  for scalar maps on convex domains), whence the import of that module; the rest of the file needs
  only Mathlib.
-/

@[expose] public section

open Set Filter Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The identity theorem from the real points -/

section RealPoints

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **A holomorphic map on an open convex set `Ω ⊂ ℂ^ι`, invariant under the complex conjugation,
which vanishes at the real points of `Ω` vanishes on `Ω`**: upstream's `eq_zero_of_real_points`
for scalar maps, applied to the continuous linear functionals, which separate the points. -/
theorem eq_zero_of_real_points_of_convex {Ω : Set (ι → ℂ)} (ho : IsOpen Ω) (hc : Convex ℝ Ω)
    (hs : ∀ w ∈ Ω, star w ∈ Ω) {F : (ι → ℂ) → E} (hF : AnalyticOnNhd ℂ F Ω)
    (h0 : ∀ w ∈ Ω, star w = w → F w = 0) {w : ι → ℂ} (hw : w ∈ Ω) : F w = 0 :=
  SeparatingDual.eq_zero_of_forall_dual_eq_zero fun ℓ ↦
    eq_zero_of_real_points ho hc hs (fun v hv ↦ ℓ.analyticAt _ |>.comp (hF v hv))
      (fun v hv hvr ↦ by simp [h0 v hv hvr]) hw

/-- **A holomorphic map near a real point which vanishes at the real points vanishes near it**:
`eq_zero_of_real_points` on a ball about the point, which is convex and invariant under the
conjugation. -/
theorem eventuallyEq_zero_of_real_points {U : Set (ι → ℂ)} (ho : IsOpen U) {F : (ι → ℂ) → E}
    (hF : AnalyticOnNhd ℂ F U) (h0 : ∀ w ∈ U, star w = w → F w = 0) {x : ι → ℂ} (hx : x ∈ U)
    (hxr : star x = x) : F =ᶠ[𝓝 x] 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 ho x hx
  have hs : ∀ w ∈ Metric.ball x r, star w ∈ Metric.ball x r := fun w hw ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
    rwa [← hxr, ← star_sub, norm_star]
  filter_upwards [Metric.ball_mem_nhds x hr] with w hw
  exact eq_zero_of_real_points_of_convex Metric.isOpen_ball (convex_ball x r) hs (hF.mono hball)
    (fun v hv hvr ↦ h0 v (hball hv) hvr) hw

end RealPoints

/-! ### Formation domains -/

/-- **A domain of a formation** (Core, "Continuation along a formation", after
`def:derived-terms`): a connected open set of `ℂ^ι` meeting the real points
`ℝ^ι = {z | star z = z}`.  The Core takes `ι = Fin m`. -/
structure FormationDomain (ι : Type*) where
  /-- The set of the parameters. -/
  carrier : Set (ι → ℂ)
  /-- The domain is open. -/
  isOpen' : IsOpen carrier
  /-- The domain is preconnected (hence connected, as it is not empty). -/
  isPreconnected' : IsPreconnected carrier
  /-- The domain meets the real points. -/
  exists_real' : ∃ z ∈ carrier, star z = z

namespace FormationDomain

variable {ι κ : Type*}

instance : SetLike (FormationDomain ι) (ι → ℂ) where
  coe := carrier
  coe_injective F F' h := by cases F; cases F'; congr

@[simp]
theorem mem_carrier {F : FormationDomain ι} {z : ι → ℂ} : z ∈ F.carrier ↔ z ∈ F :=
  Iff.rfl

variable (F : FormationDomain ι)

theorem isOpen : IsOpen (F : Set (ι → ℂ)) := F.isOpen'

theorem isPreconnected : IsPreconnected (F : Set (ι → ℂ)) := F.isPreconnected'

theorem exists_real : ∃ z ∈ F, star z = z := F.exists_real'

/-- A formation domain is connected. -/
theorem isConnected : IsConnected (F : Set (ι → ℂ)) :=
  ⟨let ⟨z, hz, _⟩ := F.exists_real; ⟨z, hz⟩, F.isPreconnected⟩

/-- **The whole space** `ℂ^ι` is a formation domain. -/
protected def univ (ι : Type*) : FormationDomain ι :=
  ⟨univ, isOpen_univ, isPreconnected_univ, 0, mem_univ _, star_zero _⟩

@[simp]
theorem mem_univ (z : ι → ℂ) : z ∈ FormationDomain.univ ι :=
  Set.mem_univ z

/-- **A ball about a real point** is a formation domain. -/
protected def ball [Fintype ι] (x : ι → ℂ) (hx : star x = x) {r : ℝ} (hr : 0 < r) :
    FormationDomain ι :=
  ⟨Metric.ball x r, Metric.isOpen_ball, (convex_ball x r).isPreconnected, x,
    Metric.mem_ball_self hr, hx⟩

@[simp]
theorem coe_ball [Fintype ι] (x : ι → ℂ) (hx : star x = x) {r : ℝ} (hr : 0 < r) :
    (FormationDomain.ball x hx hr : Set (ι → ℂ)) = Metric.ball x r :=
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The identity theorem on a formation domain** (Core, "Continuation along a formation"): a map
analytic on the domain which vanishes at its real points vanishes on it. -/
theorem eqOn_zero_of_analyticOnNhd [Fintype ι] {f : (ι → ℂ) → E} (hf : AnalyticOnNhd ℂ f F)
    (h0 : ∀ z ∈ F, star z = z → f z = 0) : EqOn f 0 F :=
  let ⟨_, hx, hxr⟩ := F.exists_real
  hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero F.isPreconnected hx
    (eventuallyEq_zero_of_real_points F.isOpen hf h0 hx hxr)

/-- **The identity theorem on a formation domain**: two maps analytic on the domain which agree at
its real points agree on it. -/
theorem eqOn_of_analyticOnNhd [Fintype ι] {f g : (ι → ℂ) → E} (hf : AnalyticOnNhd ℂ f F)
    (hg : AnalyticOnNhd ℂ g F) (h : ∀ z ∈ F, star z = z → f z = g z) : EqOn f g F :=
  fun _ hz ↦ sub_eq_zero.1 <|
    F.eqOn_zero_of_analyticOnNhd (hf.sub hg) (fun w hw hwr ↦ sub_eq_zero.2 (h w hw hwr)) hz

/-- **The identity theorem on a formation domain, for holomorphic maps** (Core, "Continuation
along a formation": "holomorphic prescriptions which agree at real parameters agree throughout by
the identity theorem"): two maps complex differentiable on the domain, with values in a complete
space, which agree at its real points agree on it. -/
theorem eqOn_of_differentiableOn [Finite ι] [CompleteSpace E] {f g : (ι → ℂ) → E}
    (hf : DifferentiableOn ℂ f F) (hg : DifferentiableOn ℂ g F)
    (h : ∀ z ∈ F, star z = z → f z = g z) : EqOn f g F :=
  have := Fintype.ofFinite ι
  F.eqOn_of_analyticOnNhd (HoloOsgood.analyticOnNhd_of_differentiableOn F.isOpen hf)
    (HoloOsgood.analyticOnNhd_of_differentiableOn F.isOpen hg) h

end FormationDomain

/-! ### Substitutions of the parameters -/

/-- **A holomorphic substitution of the parameters** of a formation (Core, "Continuation along a
formation": "restrictions, holomorphic substitutions […] retain the original family"): a map from
the formation domain `F'` into `F`, complex differentiable on `F'`, with real values at the real
points of `F'`. -/
structure FormationMap {ι κ : Type*} (F' : FormationDomain κ)
    (F : FormationDomain ι) where
  /-- The substitution. -/
  toFun : (κ → ℂ) → ι → ℂ
  /-- The substitution is holomorphic on `F'`. -/
  differentiableOn : DifferentiableOn ℂ toFun F'
  /-- The substitution maps `F'` into `F`. -/
  mapsTo : MapsTo toFun F' F
  /-- The substitution is real at the real points. -/
  star_eq : ∀ z ∈ F', star z = z → star (toFun z) = toFun z

namespace FormationMap

variable {ι κ ν : Type*} [Finite ι] [Finite κ] [Finite ν] {F : FormationDomain ι}
  {F' : FormationDomain κ} {F'' : FormationDomain ν}

/-- The identity substitution. -/
protected def id (F : FormationDomain ι) : FormationMap F F :=
  have := Fintype.ofFinite ι
  ⟨id, differentiableOn_id, mapsTo_id _, fun _ _ h ↦ h⟩

/-- **The restriction of the parameters** to a smaller formation domain. -/
def inclusion {F₀ F : FormationDomain ι} (h : (F₀ : Set (ι → ℂ)) ⊆ F) : FormationMap F₀ F :=
  have := Fintype.ofFinite ι
  ⟨id, differentiableOn_id, fun _ hz ↦ h hz, fun _ _ h ↦ h⟩

/-- **The constant substitution** at a real point of `F` (Core: "at real arguments […] we may
take the constant family"). -/
def const (F' : FormationDomain κ) {x : ι → ℂ} (hx : x ∈ F) (hxr : star x = x) :
    FormationMap F' F :=
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite ι
  ⟨fun _ ↦ x, differentiableOn_const x, fun _ _ ↦ hx, fun _ _ _ ↦ hxr⟩

/-- The composition of two substitutions. -/
def comp (g : FormationMap F' F) (g' : FormationMap F'' F') : FormationMap F'' F :=
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite ν
  ⟨g.toFun ∘ g'.toFun, g.differentiableOn.comp g'.differentiableOn g'.mapsTo,
    g.mapsTo.comp g'.mapsTo, fun z hz hzr ↦ g.star_eq _ (g'.mapsTo hz) (g'.star_eq z hz hzr)⟩

end FormationMap

/-! ### Families along a formation -/

section Families

variable {ι κ : Type*} {P E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **A family along a formation** (Core, "Continuation along a formation"): `φ` is holomorphic on
the formation domain `F` through the embedding `e : P → E` into a complex normed space, and takes
its values in the set `S` of the real points of `P` at the real points of `F` ("with real arguments
on `D ∩ ℝ^m`"). -/
structure IsFormationFamily (e : P → E) (S : Set P) (F : FormationDomain ι) (φ : (ι → ℂ) → P) :
    Prop where
  /-- The family is holomorphic. -/
  differentiableOn : DifferentiableOn ℂ (e ∘ φ) F
  /-- The family is real at the real points. -/
  mem_of_star_eq : ∀ z ∈ F, star z = z → φ z ∈ S

variable {e : P → E} {S : Set P} {F : FormationDomain ι} {F' : FormationDomain κ}
  {φ : (ι → ℂ) → P}

/-- **Substitutions retain the families** (Core, "Continuation along a formation"). -/
theorem IsFormationFamily.comp [Finite ι] [Finite κ] (hφ : IsFormationFamily e S F φ)
    (g : FormationMap F' F) :
    IsFormationFamily e S F' (φ ∘ g.toFun) :=
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  ⟨hφ.differentiableOn.comp g.differentiableOn g.mapsTo,
    fun z hz hzr ↦ hφ.mem_of_star_eq _ (g.mapsTo hz) (g.star_eq z hz hzr)⟩

/-- **The constant family** at a real point. -/
theorem isFormationFamily_const [Finite ι] {p : P} (hp : p ∈ S) :
    IsFormationFamily e S F fun _ ↦ p :=
  have := Fintype.ofFinite ι
  ⟨differentiableOn_const _, fun _ _ _ ↦ hp⟩

/-- A family along a formation with values in a larger set of real points. -/
theorem IsFormationFamily.mono (hφ : IsFormationFamily e S F φ) {S' : Set P} (h : S ⊆ S') :
    IsFormationFamily e S' F φ :=
  ⟨hφ.differentiableOn, fun z hz hzr ↦ h (hφ.mem_of_star_eq z hz hzr)⟩

/-- **The image of a family under a map** which is holomorphic through the embeddings and maps the
real points to real points. -/
theorem IsFormationFamily.map [Finite ι] {Q E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    {e' : Q → E'} {S' : Set Q} (hφ : IsFormationFamily e S F φ) {g : P → Q} {L : E → E'}
    (hL : Differentiable ℂ L) (hgL : ∀ p, e' (g p) = L (e p)) (hS : MapsTo g S S') :
    IsFormationFamily e' S' F (g ∘ φ) :=
  have := Fintype.ofFinite ι
  ⟨(hL.comp_differentiableOn hφ.differentiableOn).congr fun z _ ↦ hgL (φ z),
    fun z hz hzr ↦ hS (hφ.mem_of_star_eq z hz hzr)⟩

/-- **Two families which agree at the real points agree** on the formation domain, through an
injective embedding into a complete space. -/
theorem IsFormationFamily.eqOn [Finite ι] [CompleteSpace E] {ψ : (ι → ℂ) → P}
    (hφ : IsFormationFamily e S F φ) (hψ : IsFormationFamily e S F ψ) (he : Function.Injective e)
    (h : ∀ z ∈ F, star z = z → φ z = ψ z) : EqOn φ ψ F :=
  fun _ hz ↦ he <| F.eqOn_of_differentiableOn hφ.differentiableOn hψ.differentiableOn
    (fun w hw hwr ↦ congrArg e (h w hw hwr)) hz

end Families

end CoreLean.WilsonLoop
