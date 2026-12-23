import CoreLean.WilsonLoop.Core.LevelBondProjSymbol
import CoreLean.WilsonLoop.Core.LevelConfigAgreement
import CoreLean.WilsonLoop.Core.ReferenceBondStencil
import CoreLean.WilsonLoop.Core.UnitProjectionTransfer

/-!
# The star projection as a stencil on one reference torus

## Main statements

* `ZeroCouplingSetting.lieForm_levelStarChart_agree` transfers the extension by zero
  in a box about a cell centre from a reference chart.
* `ZeroCouplingSetting.isDecimatedBondLocalStencil_lieFormProj` reads each row of the
  varying projection at the origin of a sufficiently large reference torus.

## Implementation notes

The offsets of the cell and the boxes of its bonds fit in a fixed box at level `j`.
Read the forms there in cell coordinates and the configuration on the larger fine box
of `GridMaps.Mpow_agree`. Only the reference torus must contain these boxes without overlap.

## References

Core `def:unit-average`(iii), `lem:unit-average-bond`, `def:unit-form` and Supplement
`S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`.
-/

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup GridMaps LatticePaths RelativeAverage

/-- Decompose an integer offset into a cell and a point in the cell, with a bound
on the cell coordinate (Supplement `S-sec:symbols`, "Cosets"). -/
private theorem exists_eq_mul_add_blockOffset {s : ℕ} (hs : 0 < s) (z : ℤ) :
    ∃ (p : ℤ) (t : Fin s), z = s * p + blockOffset s t ∧ |p| ≤ |z| + s := by
  let a : ℤ := z + ((s - 1) / 2 : ℕ)
  have hs' : 0 < (s : ℤ) := by omega
  have h₀ := Int.emod_nonneg a hs'.ne'
  have h₁ := Int.emod_lt_of_pos a hs'
  refine ⟨a / s, ⟨(a % s).toNat, by omega⟩, ?_, abs_ediv_le hs' ?_⟩
  · have e := Int.emod_add_mul_ediv a s
    simp only [blockOffset, Int.toNat_of_nonneg h₀]
    dsimp [a] at *
    omega
  · refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by omega : 1 ≤ (s : ℤ)))
    unfold a
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_of_nonneg (by positivity)]
    omega

namespace ZeroCouplingSetting

open scoped LevelAction

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m m' j : ℕ}

local notation "𝔤" => LieSpace G.lieInput_of_compactSpace

/-- The cell at the integer displacement `p` from `a` reads the offset `s p + o(t)`
from its centre (Supplement `S-sec:symbols`, "Cosets"). -/
theorem levelBondChart_equiv_ofs (hj : j ≤ n)
    (a : Site ((P.chainScales n m).cellNum (n + 1))) (p : Fin 4 → ℤ)
    (d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) :
    (P.levelBondChart n m j hj).equiv (ofs a p, d) =
      (d.1, ofs (P.levelFineSiteHom n m j a)
        fun i ↦ ((L ^ (n + 1 - j) : ℕ) : ℤ) * p i + blockOffset _ (d.2 i)) := by
  rw [levelBondChart_equiv_apply]
  refine Prod.ext rfl ?_
  change P.levelFineSiteHom n m j (ofs a p) + _ = _
  unfold ofs
  rw [map_add, ← P.cast_towerTranslationHom hj (fun i ↦ (p i : ZMod _)),
    P.towerTranslationHom_intCast (hj.trans n.le_succ), Site.cast_intCast, add_assoc]
  congr 1
  funext i
  simp only [Pi.add_apply, Int.cast_add, Nat.cast_pow]

/-- **The extension by zero in the cell coordinates** (Core `def:unit-average`(iii)).
The star indices are independent of the torus and the values at central indices vanish. -/
theorem lieForm_levelBondChart (hj : j ≤ n)
    (f : (P.levelSets n m j hj).starBonds → 𝔤)
    (a : Site ((P.chainScales n m).cellNum (n + 1)))
    (d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) :
    let b := (P.levelBondChart n m j hj).equiv (a, d)
    lieForm G.lieInput_of_compactSpace _ f b.1 b.2 =
      if h : ¬IsCentralCellBond L _ d then
        LieSpace.val (f ((P.levelStarChart n m j hj).equiv (a, ⟨d, h⟩))) else 0 := by
  intro b
  have hb : b ∈ (P.levelSets n m j hj).starBonds ↔ ¬IsCentralCellBond L _ d := by
    rw [mem_starBonds_levelSets_iff, show b = _ from P.levelBondChart_equiv_apply n m j hj a d,
      exists_unitCentralBond_eq_iff]
    rfl
  split
  · exact lieForm_apply_of_mem f (hb.mpr ‹_›)
  · exact lieForm_apply_of_notMem f (mt hb.mp ‹_›)

/-- **The extension of a star field agrees on a whole box** (Core `def:unit-average`(iii)).
Read the reference cells at their signed integer representatives from the centre `a`.
The side bound ensures that all the cells meeting the box use these representatives. -/
theorem lieForm_levelStarChart_agree (hj : j ≤ n) {R : ℕ}
    (hR : 2 * (R + L ^ (n + 1 - j)) < (P.chainScales n m').cellNum (n + 1))
    {a : Site ((P.chainScales n m).cellNum (n + 1))}
    {f : (P.levelSets n m j hj).starBonds → 𝔤} {g : (P.levelSets n m' j hj).starBonds → 𝔤}
    (hg : ∀ p d, g ((P.levelStarChart n m' j hj).equiv (p, d)) =
      f ((P.levelStarChart n m j hj).equiv (ofs a (ZMod.piValMinAbs p), d)))
    (z : Fin 4 → ℤ) (hz : ∀ i, |z i| ≤ R) (μ : Fin 4) :
    lieForm G.lieInput_of_compactSpace _ f μ (ofs (P.levelFineSiteHom n m j a) z) =
      lieForm G.lieInput_of_compactSpace _ g μ (ofs (P.levelFineSiteHom n m' j 0) z) := by
  choose p t hp ht using fun i ↦
    exists_eq_mul_add_blockOffset (pow_pos P.odd_L.pos (n + 1 - j)) (z i)
  have he : ZMod.piValMinAbs
      (fun i ↦ (p i : ZMod ((P.chainScales n m').cellNum (n + 1)))) = p := by
    apply ZMod.piValMinAbs_intCast_of_two_mul_abs_lt
    intro i
    have := ht i
    have hz' := hz i
    omega
  have e := P.lieForm_levelBondChart hj f (ofs a p) (μ, t)
  have e' := P.lieForm_levelBondChart hj g (ofs 0 p) (μ, t)
  simp only [levelBondChart_equiv_ofs, ← hp] at e e'
  rw [e, e']
  split
  · rw [hg, show ofs (0 : Site ((P.chainScales n m').cellNum (n + 1))) p =
      (fun i ↦ (p i : ZMod _)) by exact zero_add _, he]
  · rfl

/-- The box used by a row of the projection starts at the same integer offset
on all tori (Core `def:unit-average`(iii)). The frame is taken relative to the cell centre. -/
private theorem exists_centralFrame_offset (hj : j ≤ n)
    (d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) :
    ∃ w : Fin 4 → ℤ, (∀ i, |w i| ≤ ((L ^ (n + 1 - j) + L : ℕ) : ℤ)) ∧
      ∀ m a, centralFrame (P.chainScales n m).L ((P.levelBondChart n m j hj).equiv (a, d)) =
        ((d.1, IsCentralCellBond L _ d), ofs (P.levelFineSiteHom n m j a) w) := by
  let z := fun i ↦ blockOffset _ (d.2 i)
  let u : Fin 4 → ℤ := Pi.single d.1 ((L / 2 : ℕ) : ℤ)
  refine ⟨z - u, fun i ↦ ?_, fun m a ↦ ?_⟩
  · refine (abs_sub _ _).trans ?_
    have hz := natAbs_blockOffset_le P.odd_L.pow (d.2 i)
    have hu : |u i| ≤ (L : ℤ) := by
      by_cases h : i = d.1
      · rw [h, show u d.1 = _ from Pi.single_eq_same _ _, abs_of_nonneg (by positivity)]
        omega
      · simp [u, h]
    rw [Int.abs_eq_natAbs]
    unfold z
    omega
  · rw [levelBondChart_equiv_apply]
    refine Prod.ext (Prod.ext rfl (propext (exists_unitCentralBond_eq_iff _ _ _))) ?_
    let b : Fin 4 × Site (P.levelFineSize n m j) := (d.1, ofs (P.levelFineSiteHom n m j a) z)
    apply add_right_cancel (b := fun i ↦ (u i : ZMod (P.levelFineSize n m j)))
    refine (centralFrame_snd_add b).trans ?_
    change ofs (P.levelFineSiteHom n m j a) z = ofs (ofs (P.levelFineSiteHom n m j a) (z - u)) u
    rw [LatticePaths.ofs_ofs, sub_add_cancel]

/-- The projected field on all bonds is computed by applying the full projection to the
zero extension (Core `def:unit-average`(iii)), then projecting the values onto the Lie algebra. -/
private theorem lieFormProj_levelUnitDataAt_apply (hj : j ≤ n) (U : Config N (P.levelSize n m 0))
    (f : LieSpace.L2 G.lieInput_of_compactSpace (P.levelSets n m j hj).starBonds)
    (b : Fin 4 × Site (P.levelFineSize n m j)) :
    (lieFormProj G.lieInput_of_compactSpace (P.levelUnitDataAt n m j hj U).proj
      (P.levelSets n m j hj).starBonds f).ofLp b =
    LieSpace.proj G.lieInput_of_compactSpace
      (unitProj P.r (P.chainScales n m).L (P.levelUnitDataAt n m j hj U).config Finset.univ
        (lieForm G.lieInput_of_compactSpace _ f.ofLp) b.1 b.2) := by
  rw [lieFormProj_apply, LieSpace.compressForm1L2, LinearMap.comp_apply,
    LieSpace.ofLp_projForm1L2_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    valForm1L2_extendL2, UnitFormData.proj_apply, ← P.coarse_levelSets n m j hj]
  rfl

/-- **The varying projection is a decimated bond-local stencil** (Supplement
`S-sec:symbols`, `S-eq:vertex-symbols`, Core `def:unit-average`(iii)). The reference torus
`m'` need only contain the relevant cells and fine bonds. Its matrix entries at the origin
give the same coefficients on every target torus `m`. -/
theorem isDecimatedBondLocalStencil_lieFormProj (hj : j ≤ n) {R : ℕ}
    (hR : L ^ (n + 1 - j) + L + (3 * (L / 2) + 1) ≤ R)
    (hc : 2 * (R + L ^ (n + 1 - j)) < (P.chainScales n m').cellNum (n + 1))
    (hf : 2 * radL ((L - 1) / 2) j R < P.levelSize n m' 0) (m : ℕ) :
    IsDecimatedBondLocalStencil (P.levelStarChart n m j hj) (P.levelBondChart n m j hj)
      id (P.towerTranslationHom n m 0) ZMod.piValMinAbs Prod.fst (fun x ↦ ZMod.piValMinAbs x.2)
      (referenceStencilCoeff (P.levelStarChart n m' j hj) (P.levelBondChart n m' j hj)
        (bareMapFamily G.lieInput_of_compactSpace fun U ↦
          lieFormProj G.lieInput_of_compactSpace (P.levelUnitDataAt n m' j hj U).proj
            (P.levelSets n m' j hj).starBonds))
      (bareMapFamily G.lieInput_of_compactSpace fun U ↦
        lieFormProj G.lieInput_of_compactSpace (P.levelUnitDataAt n m j hj U).proj
          (P.levelSets n m j hj).starBonds) := by
  apply isDecimatedBondLocalStencil_of_reference
  intro b f a d g hg
  let b' := fun x : Fin 4 × Site (P.levelSize n m' 0) ↦
    b (x.1, ofs (P.towerTranslationHom n m 0 a) (ZMod.piValMinAbs x.2))
  have hV := P.levelUnitDataAt_config_agree hj (m' := m') (R := R) (a := a) (a' := 0)
    (U := (expField G.lieInput_of_compactSpace 1 b).toConfig)
    (U' := (expField G.lieInput_of_compactSpace 1 b').toConfig) (by
      intro v hv μ
      have he : ZMod.piValMinAbs (fun i ↦ (v i : ZMod (P.levelSize n m' 0))) = v :=
        ZMod.piValMinAbs_intCast_of_two_mul_abs_lt fun i ↦ by have := hv i; omega
      simp [b', ofs, he, expField_apply, GField.toConfig_apply])
  simp only [bareMapFamily, LinearMap.coe_toContinuousLinearMap', lieFormProj_levelUnitDataAt_apply]
  apply congrArg (LieSpace.proj _)
  obtain ⟨w, hw, he⟩ := P.exists_centralFrame_offset hj d
  apply unitProj_apply_eq_of_agree (P.chainScales n m).odd_L
    ((P.chainScales n m).two_le_cellNum _) ((P.chainScales n m').two_le_cellNum _)
  · erw [he m a, he m' 0]
  erw [he m a, he m' 0]
  intro v hv ν
  have hb : ∀ i, |(w + v) i| ≤ (R : ℤ) := by
    intro i
    refine (abs_add_le _ _).trans ?_
    have hv' := setOf_inR_subset_offsetBox (L / 2) (a := (ν, v)) hv i
    exact (add_le_add (hw i) hv').trans (by exact_mod_cast hR)
  erw [LatticePaths.ofs_ofs, LatticePaths.ofs_ofs]
  exact ⟨(hV _ hb ν).symm, P.lieForm_levelStarChart_agree hj hc hg _ hb ν⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
