import CoreLean.WilsonLoop.Core.UnitDataTranslation
import CoreLean.WilsonLoop.GaugeGroup.LieL2
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.TranslationL2Congr

/-!
# The chart and the operators of `log Z` between data related by a symmetry of the lattice

Let `d`, `d'` be data of the form of the unit lattice whose averages are related by a symmetry
`h` of the block lattice, `V' = kV` with `k = h.scale L` (as the data of a step at `U` and at the
pull-back of `U` along the lift of `h`, `config_torusUnitData_act`), with the same radius and with
the sets of `d'` the pre-images of those of `d`.  Where the loops of `V` lie strictly inside the
ball (the regime of `unitQ_pullback`), the maps of `def:unit-average` are carried from `d` to `d'`
by the pull-backs `k^*_V` of the functions on the bonds of the unit lattice and `h^*_{M V}` of
those of the block lattice (Core `lem:permuted-grid-maps`, `def:grid-maps`(iii)):

* the projection `C = 1 - h L Q̃` is covariant, `C' k^*_V = k^*_V C` (`unitProj_pullback`, from
  the covariance of `Q̃` and of `h`, `unitQ_pullback`, `unitH_pullback`), and so is the chart on
  the star bonds, `C' (k^*_V B̃) = k^*_V (C B̃)` (`UnitFormData.unitProjLie_lieFormPullback`); no
  real setting is needed;
* the maps `L q_c` are covariant (`unitQcLie_pullback`);
* for forms `β`, `β'` with `β'(k^*_V X, k^*_V X') = β(X, X')`, the operators `Γ_β = C^* β C` on the
  `ℓ²` functions on the star bonds are conjugate, `Γ'_{β'} k^*_V = k^*_V Γ_β`
  (`UnitFormData.starGammaOf_lieFormPullbackL2`);
* for a translation, whose weights are trivial, the maps of the central bonds are conjugate,
  `(L q)' h^* = h^* (L q)` (`UnitFormData.centralMap_lieFormPullbackL2_translation`).

The pull-backs on the `ℓ²` functions are the weighted permutations
`LatticeSymm.lieFormPullbackL2` (`LinearIsometryEquiv.piLpCongr` along the image of the bonds,
with the weights of `LatticeSymm.pullbackWeight`), linear isometries between the `ℓ²` spaces of
the bonds of `d` and of `d'`.  These statements are the two-data forms of the invariance of the
chart and of `Γ` under the translations which fix the data (`UnitFormData.unitProjLie_translate`,
`UnitFormData.inner_starGammaOf_starRep`, `UnitFormData.centralMap_coarseRep`).

## Main definitions

* `CoreLean.WilsonLoop.LatticeSymm.lieFormPullbackL2`: `k^*_V` on the `𝔤`-valued `ℓ²` functions
  on a set of bonds, onto those on its pre-image.

## Main statements

* `CoreLean.WilsonLoop.unitProj_pullback`, `CoreLean.WilsonLoop.unitQcLie_pullback`.
* `CoreLean.WilsonLoop.UnitFormData.unitProjLie_lieFormPullback`,
  `UnitFormData.starGammaOf_lieFormPullbackL2`,
  `UnitFormData.centralMap_lieFormPullbackL2_translation`.

## References

* Core `def:unit-average`, `def:grid-maps`(iii), `lem:permuted-grid-maps`, `def:unit-form`(iii).
* Supplement `S-sec:symbols` ("Cosets").
-/

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open GaugeGroup

/-! ### The maps of the unit lattice -/

section UnitMaps

variable {m L : ℕ} [NeZero m] [NeZero (L * m)] {G : GaugeGroup N} {r : ℝ}
  (hr : G.IsLogRadius r) (hL : Odd L) {V : Config N (L * m)} (hV : LatticeKappa.IsGField G V)
  (hl : V.AvgLoopsLtIn r L) (h : LatticeSymm m)
include hr hL hV hl

/-- **The projection `C = 1 - h L Q̃` is covariant under the symmetries of the block lattice**
(Core `def:unit-average`(iii), `lem:permuted-grid-maps`): for blocks of an odd side `L`, a gauge
field `V` with values in `G` whose loops lie strictly inside the ball, and sets `cs'` the
pre-image of `cs`, `C(kV, cs') (k^*_V B) = k^*_V (C(V, cs) B)`, `k = h.scale L`
(`unitQ_pullback`, `unitH_pullback`). -/
theorem unitProj_pullback {cs cs' : Finset (Fin 4 × Site m)}
    (hcs : ∀ c, h.imageBond c ∈ cs ↔ c ∈ cs') (B : Form1 N (L * m)) :
    unitProj r L (AverageHolo.act (h.scale L).bond V) cs' ((h.scale L).formPullback V B) =
      (h.scale L).formPullback V (unitProj r L V cs B) := by
  rw [unitProj_apply, unitProj_apply, unitQ_pullback hr hV hl h, ← map_smul,
    unitH_pullback hr hL hV hl h hcs, map_sub]

/-- **The maps `L q_c` of `𝔤` are covariant under the symmetries of the block lattice** (Core
`def:unit-average`(ii), `lem:permuted-grid-maps`): `L q_c(kV) = w_c ∘ L q_{h_* c}(V) ∘ w'⁻¹`, where
`w_c` is the weight of the pull-back `h^*_{M V}` at `c` and `w'` that of `k^*_V` at the central
bond of `c` (`unitQc_pullback`; the weights commute with the projection onto `𝔤`). -/
theorem unitQcLie_pullback (hG : G.LieInput) (c : Fin 4 × Site m) (X : LieSpace hG) :
    unitQcLie hG r L (AverageHolo.act (h.scale L).bond V) c X =
      h.pullbackWeight hG (hV.blockAverage hG hr) c (unitQcLie hG r L V (h.imageBond c)
        (((h.scale L).pullbackWeight hG hV (unitCentralBond L c)).symm X)) := by
  set w' := (h.scale L).pullbackWeight hG hV (unitCentralBond L c)
  have hX : LieSpace.val (w'.symm X) =
      ((h.scale L).formWeight V (unitCentralBond L c)).symm (LieSpace.val X) := by
    rw [ContinuousLinearEquiv.eq_symm_apply,
      ← LatticeSymm.val_pullbackWeight_eq_formWeight (h.scale L) hG hV,
      LinearIsometryEquiv.apply_symm_apply]
  rw [unitQcLie, unitQcLie, LieSpace.compress_apply, LieSpace.compress_apply,
    LatticeSymm.pullbackWeight_proj_eq_formWeight, hX]
  congr 1
  change (L : ℂ) • unitQc r L (AverageHolo.act (h.scale L).bond V) c _ =
    h.formWeight (V.blockAverage r L) c ((L : ℂ) • unitQc r L V (h.imageBond c) _)
  rw [unitQc_pullback hr hL hV hl h c, map_smul]
  rfl

end UnitMaps

/-! ### The pull-backs of the `ℓ²` functions on the bonds -/

namespace LatticeSymm

variable {n : ℕ} {G : GaugeGroup N} (hG : G.LieInput) (h : LatticeSymm n) {V : Config N n}
  (hV : LatticeKappa.IsGField G V) (T T' : Finset (Fin 4 × Site n))
  (hT : ∀ b, h.imageBond b ∈ T ↔ b ∈ T')

/-- **The pull-back `k^*_V` of the `𝔤`-valued `ℓ²` functions on a set `T` of bonds** onto those on
its pre-image `T'` (Core `def:grid-maps`(iii), `lem:norms`(iii)): the weighted permutation
(`LinearIsometryEquiv.piLpCongr`) along the image of the bonds `T' ≃ T` (`LatticeSymm.bondPermOn`)
with the weights `LatticeSymm.pullbackWeight`, a linear isometry.  It is
`LatticeSymm.lieFormPullback` on `ℓ²` (`ofLp_lieFormPullbackL2`), and `formPullbackL2` on all the
bonds. -/
def lieFormPullbackL2 : LieSpace.L2 hG T ≃ₗᵢ[ℝ] LieSpace.L2 hG T' :=
  LinearIsometryEquiv.piLpCongr 2 (h.bondPermOn T T' hT).symm fun b ↦ h.pullbackWeight hG hV b

variable {hG h hV T T' hT}

@[simp]
theorem ofLp_lieFormPullbackL2 (f : LieSpace.L2 hG T) :
    (h.lieFormPullbackL2 hG hV T T' hT f).ofLp = h.lieFormPullback hG hV T T' hT f.ofLp :=
  rfl

/-- The weights of the pull-back along a translation are trivial: a translation keeps the
orientations of the bonds. -/
@[simp]
theorem pullbackWeight_translation (t : Site n) (b : Fin 4 × Site n) :
    (translation t).pullbackWeight hG hV b = LinearIsometryEquiv.refl ℝ (LieSpace hG) :=
  rfl

end LatticeSymm

/-! ### The data related by a symmetry -/

namespace UnitFormData

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ} [NeZero m] [NeZero (L * m)]
  {d d' : UnitFormData N L m} (hr : G.IsLogRadius d.r) (hL : Odd L)
  (hV : LatticeKappa.IsGField G d.config) (hl : d.config.AvgLoopsLtIn d.r L) {h : LatticeSymm m}
  (hrr : d'.r = d.r) (hcfg : d'.config = AverageHolo.act (h.scale L).bond d.config)
  (hT' : ∀ c, h.imageBond c ∈ d.sets.coarse ↔ c ∈ d'.sets.coarse)

omit [NeZero N] [NeZero m] in
/-- **The form of `Γ_β`**: `⟪Γ_β B̃, B̃'⟫` is the polar form of `B̃ ↦ Re β(C B̃, C B̃)`
(`lieQuadForm`), for every `β`; `inner_starGammaOf_toLp` is its value for a symmetric `β`. -/
theorem inner_starGammaOf_toLp_eq_associated (d : UnitFormData N L m)
    (β : LinearMap.BilinForm ℂ (Form1 N (L * m))) (x y : d.sets.starBonds → LieSpace hG) :
    inner ℝ (d.starGammaOf hG β (WithLp.toLp 2 x)) (WithLp.toLp 2 y) =
      QuadraticMap.associated (lieQuadForm hG β d.proj d.sets.starBonds) x y := by
  rw [← fluctPairing_formOperator, fluctPairing_apply_eq_inner]
  rfl

section Chart

include hr hL hV hl hrr hcfg hT'

omit [NeZero N] in
/-- **The projection `C` of the data is covariant**: `C' (k^*_V B) = k^*_V (C B)` for data `d'`
whose average is `kV` and whose coarse bonds are the pre-image of those of `d`, with the radius of
`d` (`unitProj_pullback`). -/
theorem proj_formPullback (B : Form1 N (L * m)) :
    d'.proj ((h.scale L).formPullback d.config B) =
      (h.scale L).formPullback d.config (d.proj B) := by
  rw [proj_apply, proj_apply, hrr, hcfg, unitProj_pullback hr hL hV hl h hT']

variable (hS : ∀ b, (h.scale L).imageBond b ∈ d.sets.starBonds ↔ b ∈ d'.sets.starBonds)
  (hT : ∀ b, (h.scale L).imageBond b ∈ d.sets.fine ↔ b ∈ d'.sets.fine)

omit [NeZero N] in
/-- **The chart `C` on the star bonds is covariant** (Core `def:unit-average`(iii),
`lem:permuted-grid-maps`): `C' (k^*_V B̃) = k^*_V (C B̃)` for the functions `B̃` on the star bonds
of `d` with values in `𝔤`, the star and fine bonds of `d'` being the pre-images of those of `d`
(`proj_formPullback`; the weights commute with the projection onto `𝔤`).  No real setting is
needed. -/
theorem unitProjLie_lieFormPullback (x : d.sets.starBonds → LieSpace hG) :
    unitProjLie hG d' ((h.scale L).lieFormPullback hG hV _ _ hS x) =
      (h.scale L).lieFormPullback hG hV _ _ hT (unitProjLie hG d x) := by
  funext b
  rw [unitProjLie, compressForms_apply, LinearMap.restrictScalars_apply,
    LatticeSymm.lieForm_lieFormPullback, proj_formPullback hr hL hV hl hrr hcfg hT',
    LatticeSymm.formPullback_apply_eq_formWeight, LatticeSymm.lieFormPullback_apply,
    unitProjLie, compressForms_apply, LatticeSymm.pullbackWeight_proj_eq_formWeight]
  rfl

omit [NeZero N] in
/-- **The real form `B̃ ↦ Re β(C B̃, C B̃)` is carried by `k^*_V`** where `β'` is the pull-back of
`β`: `Re β'(C' k^*_V B̃, C' k^*_V B̃) = Re β(C B̃, C B̃)` on the star bonds. -/
theorem lieQuadForm_lieFormPullback {β β' : LinearMap.BilinForm ℂ (Form1 N (L * m))}
    (hβ : ∀ X X', β' ((h.scale L).formPullback d.config X) ((h.scale L).formPullback d.config X') =
      β X X')
    (x : d.sets.starBonds → LieSpace hG) :
    lieQuadForm hG β' d'.proj d'.sets.starBonds ((h.scale L).lieFormPullback hG hV _ _ hS x) =
      lieQuadForm hG β d.proj d.sets.starBonds x := by
  rw [lieQuadForm_apply, lieQuadForm_apply, LatticeSymm.lieForm_lieFormPullback,
    proj_formPullback hr hL hV hl hrr hcfg hT', hβ]

omit [NeZero N] in
/-- **The operators `Γ_β = C^* β C` are conjugate by `k^*_V`** (Core `def:unit-form`(iii),
`lem:permuted-grid-maps`): for forms with `β'(k^*_V X, k^*_V X') = β(X, X')`,
`Γ'_{β'} k^*_V = k^*_V Γ_β` on the `ℓ²` functions on the star bonds.  Both are the operators of
their quadratic forms (`inner_starGammaOf_toLp_eq_associated`), which `k^*_V` carries to each
other (`lieQuadForm_lieFormPullback`), and `k^*_V` is an isometry. -/
theorem starGammaOf_lieFormPullbackL2 {β β' : LinearMap.BilinForm ℂ (Form1 N (L * m))}
    (hβ : ∀ X X', β' ((h.scale L).formPullback d.config X) ((h.scale L).formPullback d.config X') =
      β X X')
    (f : LieSpace.L2 hG d.sets.starBonds) :
    d'.starGammaOf hG β' ((h.scale L).lieFormPullbackL2 hG hV _ _ hS f) =
      (h.scale L).lieFormPullbackL2 hG hV _ _ hS (d.starGammaOf hG β f) := by
  set P := (h.scale L).lieFormPullbackL2 hG hV _ _ hS
  have hQ : (lieQuadForm hG β' d'.proj d'.sets.starBonds).comp
      ((h.scale L).lieFormPullback hG hV _ _ hS).toLinearMap =
      lieQuadForm hG β d.proj d.sets.starBonds :=
    QuadraticMap.ext fun x ↦ lieQuadForm_lieFormPullback hG hr hL hV hl hrr hcfg hT' hS hβ x
  refine ext_inner_right ℝ fun g ↦ ?_
  obtain ⟨g, rfl⟩ := P.surjective g
  obtain ⟨x, rfl⟩ : ∃ x, WithLp.toLp 2 x = f := ⟨f.ofLp, WithLp.toLp_ofLp 2 f⟩
  obtain ⟨y, rfl⟩ : ∃ y, WithLp.toLp 2 y = g := ⟨g.ofLp, WithLp.toLp_ofLp 2 g⟩
  -- `P (toLp x)` is `toLp (k^*_V x)` by definition
  rw [P.inner_map_map, inner_starGammaOf_toLp_eq_associated, inner_starGammaOf_toLp_eq_associated,
    ← hQ, QuadraticMap.associated_comp]
  rfl

end Chart

/-! ### The maps of the central bonds at a translation -/

omit [NeZero N] in
include hr hL hV hl hrr in
/-- **The maps of the central bonds are conjugate by a translation** (Core `def:unit-average`(ii),
`lem:permuted-grid-maps`): for data `d'` whose average is the translate of that of `d` by `L t`,
`(L q)' (f(· + t)) = ((L q) f)(· + t)` on the `ℓ²` functions on the coarse bonds, the pull-back
along the translation (`LatticeSymm.lieFormPullbackL2`) having trivial weights
(`unitQcLie_pullback`). -/
theorem centralMap_lieFormPullbackL2_translation {t : Site m}
    (hcfg : d'.config = AverageHolo.act ((LatticeSymm.translation t).scale L).bond d.config)
    (hT' : ∀ c, (LatticeSymm.translation t).imageBond c ∈ d.sets.coarse ↔ c ∈ d'.sets.coarse)
    (f : LieSpace.L2 hG d.sets.coarse) :
    d'.centralMap hG ((LatticeSymm.translation t).lieFormPullbackL2 hG (hV.blockAverage hG hr) _ _
      hT' f) =
      (LatticeSymm.translation t).lieFormPullbackL2 hG (hV.blockAverage hG hr) _ _ hT'
        (d.centralMap hG f) := by
  refine WithLp.ofLp_injective 2 (funext fun c ↦ ?_)
  rw [centralMap_apply, LatticeSymm.ofLp_lieFormPullbackL2, LatticeSymm.ofLp_lieFormPullbackL2,
    LatticeSymm.lieFormPullback_apply, LatticeSymm.lieFormPullback_apply, centralMap_apply, hrr,
    hcfg, unitQcLie_pullback hr hL hV hl _ hG]
  rfl

end UnitFormData

end WilsonLoop

end CoreLean
