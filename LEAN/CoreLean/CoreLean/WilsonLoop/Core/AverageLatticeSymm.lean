import CoreLean.AverageCanonical
import CoreLean.WilsonLoop.Core.AverageCovariance
import CoreLean.WilsonLoop.Core.GridSymmetry

/-!
# The symmetry of the average: `lem:average`(iv)

The average `M` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:average`;
`Config.blockAverage`, `WilsonLoop.blockAverage`) commutes with the symmetries of the lattice:
`M(θU) = θ M(U)` for the translations by the points of the coarse lattice, the reflections
`x_μ ↦ -x_μ` and the permutations of the coordinates (`lem:average`(iv)).  In the convention of
`LatticeSymm.pullback`, `(hU)(b) = U(hb)`, this is `M(ĥU) = h M(U)` for every symmetry `h` of the
coarse lattice, `ĥ = h.scale L` the same symmetry of the fine lattice (`x ↦ O x + L t`).
Iterated, the average `M^j` of the order `j` of the fine lattice commutes with the lifts to the fine
lattice of the symmetries of `T^{(j)}` (`fieldAverage_pullback`), and so with those of `T^{(p)}`
for every `p ≥ j` (`CubeGrid.refineSymm`).

Upstream proves the symmetry of its averages for the three kinds of generators
(`AverageHolo.avgG_translate`, `AverageHolo.avgG_perm`, `AverageHolo.avgG_refl`, with the actions
`StraightExtension.translate`, `AverageHolo.permC`, `AverageHolo.reflC` on the configurations).
This file connects these actions to `LatticeSymm` (`LatticeSymm.act_translation`,
`LatticeSymm.act_permute`, `LatticeSymm.act_reflection`) and extends the symmetry to every symmetry
by `LatticeSymm.induction_on`.  The reflection in the direction of the bond is proved from
`lem:average`(i) (`AverageHolo.avgZ_neg_of_loop`): the reflected bond is negative, and the average
there is the inverse of the average at the positive bond.  This needs the logarithm and the ball
`‖W - 1‖ ≤ r_G` to behave under the inversion at the loops, which they do at the loops of a gauge
field with values in `G` (`Average.inBall_inv`, `Average.logU_inv_of_mem`).

Upstream has a parallel development for the signed permutations composed with translations,
`RetainedSmallField.SignedPerm` (`RetainedRegularTerms.lean`), with the averages of its
configurations in `UnitLatticeIVIso.lean` (`RetainedSmallField.SignedPerm.config_decomp`,
`avgG_config`, `Mcfg_config`, `Mpow_config`); a bridge between the two is owed.

## Main definitions

* `CoreLean.WilsonLoop.LatticeSymm.scalePow h L k`: a symmetry of a lattice as a symmetry of the
  lattice `k` steps finer, `x ↦ O x + L^k t`.

## Main statements

* `CoreLean.AverageHolo.avgZ_inBall_neg`: `lem:average`(i) for the average of `def:average` at a
  gauge field with values in `G`.
* `CoreLean.WilsonLoop.GField.toConfig_pullback`, `LatticeSymm.act_translation`,
  `LatticeSymm.act_permute`, `LatticeSymm.act_reflection`: the pull-back of the gauge fields is
  upstream's action `AverageHolo.act`, and on the generators upstream's translation, permutation
  and reflection.
* `CoreLean.WilsonLoop.blockAverage_pullback`: **`lem:average`(iv)**, `M(ĥV) = h M(V)` for every
  symmetry `h` of the coarse lattice and every gauge field `V` with values in `G`.
* `CoreLean.WilsonLoop.averagePow_pullback`: the same for the iterated average `M^k`.
* `CoreLean.WilsonLoop.fieldAverage_pullback`, `fieldAverage_pullback_refineSymm`: the averages
  `M^j` of the fine lattice commute with the lifts of the symmetries of `T^{(j)}`, and with those
  of the symmetries of `T^{(p)}`, `j ≤ p`, acting on `T^{(j)}` by `CubeGrid.refineSymm`.

## Implementation notes

* **Conventions.**  Upstream's actions are push-forwards, `(θU)(b) = U(θ⁻¹b)`, the Core's
  convention in `lem:average`(iv); `LatticeSymm.pullback` is the pull-back `(hU)(b) = U(hb)`, the
  push-forward along `h⁻¹`.  The statements are equivalent, the symmetries forming a group.
* **The values in `G`.**  The Core states (iv) for all configurations `𝐔 ∈ 𝒢^{(j-1)}_c`; the
  reflection in the direction of the bond reads `M` at the reversed bond, where `lem:average`(i)
  is needed.  For the average with the ball `‖W - 1‖ ≤ r_G` of `def:average` this holds at the
  unitary configurations, and the statements here are for the gauge fields with values in `G`,
  which is what the construction uses.  The complex configurations are upstream's
  (`AverageHolo.avgLogZ_translate`, `avgLogZ_perm`, `avgLogZ_refl`, with the series `Log`).
* **Any `L`.**  The blocks of `Config.blockAverage` have the offsets `[-L/2, L/2]⁴` for every `L`,
  which the reflections preserve, so the statements hold for every `L`, not only for odd `L`.

## References

* Core `def:average`, `lem:average`(i), (iv) and their proofs; [WL], the paragraph before
  `cor:symmetries`.
-/

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace AverageHolo

open LatticePaths LatticeKappa

variable {n : ℕ} {ι : Type*} [Fintype ι] {P : ι → Type*} [∀ x, Fintype (P x)]

/-- **`lem:average`(i) for the average of the Core at a gauge field**: for a configuration with
values in `G` the average with the ball `‖W - 1‖ ≤ r_G` and the logarithm series at the bond
`(y + Le_κ, y)` of length `-L` is the inverse of the average at `(y, y + Le_κ)`.  The loops are
unitary, so the ball and the logarithm behave under `W ↦ k⁻¹W⁻¹k` as `avgZ_neg_of_loop` asks
(`Average.inBall_inv`, `Average.logU_inv_of_mem`). -/
theorem avgZ_inBall_neg [NeZero n] {G : GaugeGroup N} {r : ℝ} (hr : G.IsLogRadius r)
    {V : Config N n} (hV : IsGField G V) (y : Site n) (κ : Fin 4) (L : ℤ) (off : ι → Fin 4 → ℤ)
    (ord : ∀ x, P x → List (Fin 4)) :
    avgZ (Average.InBall r) Average.logU V (ofs y (Pi.single κ L)) κ (-L) off ord =
      (avgZ (Average.InBall r) Average.logU V y κ L off ord)⁻¹ := by
  have hk := G.carrier.inv_mem (hV.hol_mem (segZ κ y L))
  refine avgZ_neg_of_loop V y κ L off ord (fun x Γ Γ' ↦ ?_) fun x Γ Γ' hW ↦ ?_
  · have := Average.inBall_conj_of_mem (r := r) _ hk (V.hol (lpathZ y κ L off ord x Γ Γ'))⁻¹
    rw [inv_inv] at this
    exact this.trans (Average.inBall_inv (G.unitary _ (hV.hol_mem _)) r)
  · have := Average.logU_conj (V.hol (segZ κ y L))⁻¹ (V.hol (lpathZ y κ L off ord x Γ Γ'))⁻¹
    rw [inv_inv] at this
    rw [this, Average.logU_inv_of_mem hr (hV.hol_mem _) hW, Ad_neg]

end AverageHolo

namespace WilsonLoop

variable {n : ℕ}

/-! ### The generators and upstream's actions -/

namespace LatticeSymm

/-- The permutation of the coordinates acts on the bonds by upstream's `AverageHolo.permB`. -/
theorem bond_permute (σ : Equiv.Perm (Fin 4)) :
    (permute σ : LatticeSymm n).bond = AverageHolo.permB σ := by
  funext b
  obtain ⟨x, μ, s⟩ := b
  simp only [permute, bond, AverageHolo.permB, signedPerm_perm, signedPerm_sign, Bond.mk.injEq,
    true_and]
  refine ⟨funext fun ν ↦ ?_, by cases s <;> rfl⟩
  simp [site, eps, AverageHolo.permSite]

/-- The reflection `x_μ ↦ -x_μ` acts on the bonds by upstream's `AverageHolo.reflB`. -/
theorem bond_reflection (μ : Fin 4) :
    (reflection μ 0 : LatticeSymm n).bond = AverageHolo.reflB μ := by
  funext b
  simp only [reflection_zero_eq_signedPerm, bond, AverageHolo.reflB, signedPerm_perm,
    signedPerm_sign, Bond.mk.injEq]
  refine ⟨funext fun ν ↦ ?_, rfl, ?_⟩
  · by_cases hν : ν = μ <;> simp [site, eps, AverageHolo.reflSite, hν, Equiv.Perm.one_def]
  · by_cases hb : b.dir = μ <;> cases b.pos <;> simp [hb]

/-- The pull-back along the translation by `t` is upstream's translation by `-t`. -/
theorem act_translation (t : Site n) (U : Config N n) :
    AverageHolo.act (translation t).bond U = StraightExtension.translate U (-t) := by
  funext μ x
  simp [AverageHolo.act, StraightExtension.translate, Config.val]

/-- The pull-back along the permutation `σ` is upstream's push-forward along `σ⁻¹`. -/
theorem act_permute (σ : Equiv.Perm (Fin 4)) (U : Config N n) :
    AverageHolo.act (permute σ : LatticeSymm n).bond U = AverageHolo.permC σ⁻¹ U := by
  rw [bond_permute]
  rfl

/-- The pull-back along the reflection is upstream's reflection. -/
theorem act_reflection (μ : Fin 4) (U : Config N n) :
    AverageHolo.act (reflection μ 0 : LatticeSymm n).bond U = AverageHolo.reflC μ U := by
  rw [bond_reflection]
  rfl

/-! ### The symmetries of the lattices `k` steps finer -/

variable (h : LatticeSymm n) (L : ℕ)

/-- **A symmetry of a lattice as a symmetry of the lattice `k` steps finer**, `x ↦ O x + L^k t`
(`scale` iterated): the lattice is included in the finer one by `coarseIncl`. -/
def scalePow : (k : ℕ) → LatticeSymm (fineSize L n k)
  | 0 => h
  | k + 1 => (scalePow k).scale L

@[simp] theorem scalePow_zero : h.scalePow L 0 = h := rfl

theorem scalePow_succ (k : ℕ) : h.scalePow L (k + 1) = (h.scalePow L k).scale L := rfl

@[simp]
theorem scalePow_perm (k : ℕ) : (h.scalePow L k).perm = h.perm := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

@[simp]
theorem scalePow_sign (k : ℕ) : (h.scalePow L k).sign = h.sign := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

/-- The shift of the symmetry of the finer lattice is the included shift, `L^k t`. -/
theorem scalePow_shift (k : ℕ) : (h.scalePow L k).shift = coarseIncl L k h.shift := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (scaleSite L) ih

end LatticeSymm

/-! ### The pull-back and upstream's action -/

namespace GField

variable {G : GaugeGroup N}

/-- **The pull-back of the gauge fields is upstream's action `AverageHolo.act`** along the action
on the bonds. -/
theorem toConfig_pullback (h : LatticeSymm n) (V : GField G n) :
    (h.pullback V).toConfig = AverageHolo.act h.bond V.toConfig :=
  rfl

end GField

/-! ### `lem:average`(iv) -/

section Average

open AverageHolo

variable (G : GaugeGroup N) [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ)
  [NeZero n] [NeZero (L * n)]

/-- The symmetries of the coarse lattice with which the average commutes, a submonoid. -/
private def averageCommutes : Submonoid (LatticeSymm n) where
  carrier := {h | ∀ V : GField G (L * n),
    blockAverage G hr L ((h.scale L).pullback V) = h.pullback (blockAverage G hr L V)}
  one_mem' V := by
    simp only [LatticeSymm.scale_one, LatticeSymm.pullback_one]
  mul_mem' {h k} hh hk V := by
    simp only [Set.mem_ofPred_eq] at hh hk
    rw [LatticeSymm.scale_mul, LatticeSymm.pullback_mul, hk, hh, LatticeSymm.pullback_mul]

private theorem translation_mem_averageCommutes (t : Site n) :
    LatticeSymm.translation t ∈ averageCommutes G hr L := fun V ↦ by
  refine GField.toConfig_injective (funext fun μ ↦ funext fun y ↦ ?_)
  change ((blockAverage G hr L _ μ y : G.carrier) : GLN) =
    (((blockAverage G hr L V).val ((LatticeSymm.translation t).bond ⟨y, μ, true⟩) : G.carrier) :
      GLN)
  rw [coe_blockAverage_apply, Config.blockAverage_eq_avgG, GField.toConfig_pullback,
    LatticeSymm.scale_translation, LatticeSymm.act_translation, LatticeSymm.bond_translation,
    GField.coe_val]
  have e : scaleSite L y = scaleSite L (y + t) + -scaleSite L t := by
    rw [scaleSite_add, add_neg_cancel_right]
  rw [e, avgG_translate]
  rfl

private theorem permute_mem_averageCommutes (σ : Equiv.Perm (Fin 4)) :
    (LatticeSymm.permute σ : LatticeSymm n) ∈ averageCommutes G hr L := fun V ↦ by
  refine GField.toConfig_injective (funext fun μ ↦ funext fun y ↦ ?_)
  change ((blockAverage G hr L _ μ y : G.carrier) : GLN) =
    (((blockAverage G hr L V).val ((LatticeSymm.permute σ).bond ⟨y, μ, true⟩) : G.carrier) : GLN)
  rw [coe_blockAverage_apply, Config.blockAverage_eq_avgG, GField.toConfig_pullback,
    LatticeSymm.scale_permute, LatticeSymm.act_permute, LatticeSymm.bond_permute, GField.coe_val,
    Config.val]
  have e : scaleSite L y = permSite σ⁻¹ (scaleSite L (permSite σ y)) := by
    funext ν
    simp [scaleSite, permSite, Equiv.Perm.inv_def]
  have e' : μ = σ⁻¹ (σ μ) := by simp
  conv_lhs => rw [e, e']
  rw [avgG_perm]
  rfl

private theorem reflection_mem_averageCommutes (μ₀ : Fin 4) :
    (LatticeSymm.reflection μ₀ 0 : LatticeSymm n) ∈ averageCommutes G hr L := fun V ↦ by
  refine GField.toConfig_injective (funext fun μ ↦ funext fun y ↦ ?_)
  change ((blockAverage G hr L _ μ y : G.carrier) : GLN) =
    (((blockAverage G hr L V).val ((LatticeSymm.reflection μ₀ 0).bond ⟨y, μ, true⟩) :
      G.carrier) : GLN)
  rw [coe_blockAverage_apply, Config.blockAverage_eq_avgG, GField.toConfig_pullback,
    LatticeSymm.scale_reflection_zero, LatticeSymm.act_reflection, LatticeSymm.bond_reflection,
    GField.coe_val]
  have hrefl : ∀ x : Site n, reflSite μ₀ (scaleSite L x) = scaleSite L (reflSite μ₀ x) := fun x ↦ by
    funext ν
    by_cases hν : ν = μ₀
    · subst hν
      have e : reflSite ν x ν = -x ν := by simp [reflSite]
      rw [show reflSite ν (scaleSite L x) ν = -scaleSite L x ν by simp [reflSite]]
      change -scaleSite L x ν = ((L * (reflSite ν x ν).val : ℕ) : ZMod (L * n))
      rw [e]
      exact (congrFun (scaleSite_neg L x) ν).symm
    · simp [reflSite, hν, scaleSite]
  by_cases hμ : μ = μ₀
  · subst hμ
    -- the reflected bond is negative: `M` there is the inverse of `M` at the positive bond
    have h1 := avgG_refl (Average.InBall r) Average.logU μ V.toConfig
      (scaleSite L (reflSite μ y - unit n μ)) μ (L / 2) L
    have hu : reflSite μ (unit n μ) = -unit n μ := by simp [reflSite_unit]
    simp only [↓reduceIte] at h1
    rw [hrefl, reflSite_sub, reflSite_reflSite, hu, sub_neg_eq_add,
      scaleSite_add, scaleSite_unit, ← natCast_zsmul, ← ofs_single] at h1
    rw [avgG, avgZ_inBall_neg hr (V := reflC μ V.toConfig)
      (act_isGField V.isGField_toConfig _)] at h1
    rw [show reflB μ ⟨y, μ, true⟩ = ⟨reflSite μ y, μ, false⟩ by simp [reflB],
      ← inv_inv (avgG _ _ _ _ _ _ _)]
    exact congrArg (·⁻¹) h1
  · have h1 := avgG_refl (Average.InBall r) Average.logU μ₀ V.toConfig
      (scaleSite L (reflSite μ₀ y)) μ (L / 2) L
    simp only [hμ, ↓reduceIte] at h1
    rw [hrefl, reflSite_reflSite] at h1
    rw [show reflB μ₀ ⟨y, μ, true⟩ = ⟨reflSite μ₀ y, μ, true⟩ by simp [reflB, hμ]]
    exact h1

/-- **`lem:average`(iv)**: the average commutes with the symmetries of the lattice,
`M(ĥV) = h M(V)` for every symmetry `h` of the coarse lattice, `ĥ = h.scale L` the same symmetry
of the fine lattice, and every gauge field `V` with values in `G`, for every `L` (the blocks
`[-L/2, L/2]⁴` are symmetric).  In the Core's convention `(θU)(b) = U(θ⁻¹b)` this is
`M(θU) = θ M(U)`.  By `LatticeSymm.induction_on` it suffices to treat the translations, the
permutations of the coordinates and the reflections, for which it is upstream's
`AverageHolo.avgG_translate`, `AverageHolo.avgG_perm`, `AverageHolo.avgG_refl`, with
`lem:average`(i) for the reflection in the direction of the bond (`AverageHolo.avgZ_inBall_neg`).
Upstream's `RetainedSmallField.SignedPerm.avgG_config` is a parallel statement for its signed
permutations composed with translations. -/
theorem blockAverage_pullback (h : LatticeSymm n) (V : GField G (L * n)) :
    blockAverage G hr L ((h.scale L).pullback V) = h.pullback (blockAverage G hr L V) := by
  have key : h ∈ averageCommutes G hr L :=
    LatticeSymm.induction_on (P := (· ∈ averageCommutes G hr L)) h (Submonoid.one_mem _)
      (fun _ _ ↦ Submonoid.mul_mem _) (translation_mem_averageCommutes G hr L)
      (permute_mem_averageCommutes G hr L) (reflection_mem_averageCommutes G hr L)
  exact key V

end Average

section Iterate

variable (G : GaugeGroup N) [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ)
  [NeZero L] [NeZero n]

/-- **`lem:average`(iv) iterated**: the average `M^k` commutes with the symmetries,
`M^k(ĥV) = h M^k(V)` with `ĥ = h.scalePow L k`, `x ↦ O x + L^k t`, the same symmetry of the
lattice `k` steps finer (`blockAverage_pullback`). -/
theorem averagePow_pullback (k : ℕ) (h : LatticeSymm n) (V : GField G (fineSize L n k)) :
    averagePow G hr L k ((h.scalePow L k).pullback V) = h.pullback (averagePow G hr L k V) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [averagePow_succ, averagePow_succ, ← ih]
    exact congrArg _ (blockAverage_pullback G hr L _ V)

end Iterate

section Scales

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (S : Scales) (hr : G.IsLogRadius r)

/-- The lift of a symmetry of `T^{(j)}` to the fine lattice, read on the lattice `j` steps finer
than `T^{(j)}`, is the symmetry `x ↦ O x + L^j t` of that lattice (Core `def:lattices`: the points
of `T^{(j)}` are the fine sites with coordinates in `L^j ℤ`). -/
theorem Scales.cast_liftSymm_cells {j : ℕ} (hj : j ≤ S.k) (h : LatticeSymm (S.cellNum j)) :
    ((S.cells j hj).liftSymm h).cast (S.fineSize_cellNum (by omega)) = h.scalePow S.L j := by
  ext μ
  · simp only [LatticeSymm.cast_perm, LatticeSymm.scalePow_perm]
    rfl
  · simp only [LatticeSymm.cast_sign, LatticeSymm.scalePow_sign]
    rfl
  · rw [LatticeSymm.cast_shift, LatticeSymm.scalePow_shift, coarseIncl_apply]
    change Site.cast _ (fun σ ↦ ((S.L ^ j * (h.shift σ).val : ℕ) : ZMod S.size)) μ = _
    rw [Site.cast_natCast]

/-- **`lem:average`(iv) for the averages of the fine lattice**: `M^j(ĥV) = h M^j(V)` for every
symmetry `h` of `T^{(j)}`, `ĥ = (S.cells j).liftSymm h` its lift `x ↦ O x + L^j t` to the fine
lattice, and every gauge field `V` with values in `G`. -/
theorem fieldAverage_pullback {j : ℕ} (hj : j ≤ S.k) (h : LatticeSymm (S.cellNum j))
    (V : GField G S.size) :
    fieldAverage S hr j hj (((S.cells j hj).liftSymm h).pullback V) =
      h.pullback (fieldAverage S hr j hj V) := by
  unfold fieldAverage
  rw [LatticeSymm.cast_pullback, Scales.cast_liftSymm_cells, averagePow_pullback]

/-- **The averages `M^j` commute with the symmetries of the coarser lattices** (Core
`lem:average`(iv) for the averages of all orders): for `j ≤ p`, a symmetry `h` of `T^{(p)}`,
lifted to the fine lattice as `x ↦ O x + L^p t`, acts on `T^{(j)}` by `CubeGrid.refineSymm`, and
`M^j(ĥV) = h_j M^j(V)`.  This is the form in which the step `n + 1` uses it, with `p = n + 1` and
`j = n, n + 1`. -/
theorem fieldAverage_pullback_refineSymm {j p : ℕ} (hjp : j ≤ p) (hp : p ≤ S.k)
    (h : LatticeSymm (S.cellNum p)) (V : GField G S.size) :
    fieldAverage S hr j (hjp.trans hp) (((S.cells p hp).liftSymm h).pullback V) =
      (CubeGrid.refineSymm (S.cells j (hjp.trans hp)) (S.cells p hp) h).pullback
        (fieldAverage S hr j (hjp.trans hp) V) := by
  have e := CubeGrid.liftSymm_refineSymm (g := S.cells j (hjp.trans hp)) (G := S.cells p hp) h
    (pow_dvd_pow S.L hjp)
  exact (congrArg (fun k ↦ fieldAverage S hr j _ (k.pullback V)) e.symm).trans
    (fieldAverage_pullback S hr _ _ V)

end Scales

end WilsonLoop

end CoreLean
