module

public import CoreLean.WilsonLoop.Core.AxialStraightData
public import CoreLean.WilsonLoop.Core.BondDeviationNorm
public import CoreLean.WilsonLoop.Core.BoxPairReal

/-!
# The averages of the background of the box

`prop:box-general`(iii) of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), first statement:
when `U^r_0` is taken in the axial gauge, its averages of the orders `i ≤ n` on the bonds in `Λ_X`
are near `1`.  By `cor:axial-straight` they are near those of the straight extension of `V^r_Λ`,
which are `1` or values of `V^r_Λ` on bonds in `Λ_X`.

## Main statements

* `CoreLean.WilsonLoop.norm_fieldAverage_straightExt_sub_one_le`: the averages of the straight
  extension of a field near `1` are near `1`.
* `CoreLean.WilsonLoop.exists_norm_fieldAverage_freeMinimiser_sub_one_le`: so are those of the
  minimiser with free data.

## References

* Core, `prop:box-general`(iii), `cor:axial-straight`, `lem:chain-transport`(iii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The bond of `T^{(n)}` crossed by a bond of a lower scale** (Core, `lem:chain-transport`(iii)):
if the two ends of a bond `b` of `T^{(i)}`, `i ≤ n`, in a union `Λ` of cells of `T^{(n)}` lie in
different cells, the bond from the cell of `b₋` in the direction of `b` lies in `Λ`. -/
theorem Scales.cubeOf_mem_bondsWithin {S : Scales} {n : ℕ} (hn : n ≤ S.k)
    {Λ : Finset (Site S.size)} (hΛ : (S.cells n hn).IsUnion Λ) {i : ℕ} (hin : i ≤ n)
    {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ S.bondsWithin i (hin.trans hn) Λ)
    (h : (S.cells n hn).cubeOf ((S.cells i (hin.trans hn)).centre b.2) ≠
      (S.cells n hn).cubeOf ((S.cells i (hin.trans hn)).centre (b.2 + unit _ b.1))) :
    (b.1, (S.cells n hn).cubeOf ((S.cells i (hin.trans hn)).centre b.2)) ∈
      S.bondsWithin n hn Λ := by
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
  refine Scales.mem_bondsWithin.2 ⟨(hΛ.mem_iff_centre _).1 h₁, ?_⟩
  have e := ((S.cellsOn hin hn).cubeOf_add_unit b.2 b.1).resolve_left fun h' ↦ h <| by
    exact ((Scales.cubeOf_cellsOn hin hn _).symm.trans h'.symm).trans
      (Scales.cubeOf_cellsOn hin hn _)
  rw [Scales.cubeOf_cellsOn hin hn, Scales.cubeOf_cellsOn hin hn] at e
  exact (congrArg (fun z ↦ (S.cells n hn).centre z ∈ Λ) e).mp ((hΛ.mem_iff_centre _).1 h₂)

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The averages of the straight extension of a field near `1` are near `1`** (Core,
`lem:chain-transport`(iii)): on the bonds in a union `Λ` of cells of `T^{(n)}` they are `1` or the
values of the field on the bonds of `T^{(n)}` in `Λ`. -/
theorem norm_fieldAverage_straightExt_sub_one_le {S : Scales} (hr : G.IsLogRadius r) {n : ℕ}
    (hn : n ≤ S.k) {Λ : Finset (Site S.size)} (hΛ : (S.cells n hn).IsUnion Λ)
    {A : GField G (S.cellNum n)} {δ : ℝ} (hδ : 0 ≤ δ)
    (hA : ∀ b ∈ S.bondsWithin n hn Λ, ‖((A b.1 b.2 : GLN) : Mat) - 1‖ ≤ δ) {i : ℕ} (hin : i ≤ n)
    {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ S.bondsWithin i (hin.trans hn) Λ) :
    ‖((fieldAverage S hr i (hin.trans hn) (straightExt S n hn A) b.1 b.2 : GLN) : Mat) - 1‖ ≤
      δ := by
  rw [fieldAverage_straightExt_apply hr hin hn]
  split_ifs with h
  · simpa using hδ
  · have hb' := Scales.cubeOf_mem_bondsWithin hn hΛ hin hb h
    exact hA (b.1, (S.cells n hn).cubeOf ((S.cells i (hin.trans hn)).centre b.2)) hb'

namespace CubeTestParams

variable {C : CubeSystem} {P : CubeTestParams C G} {n : ℕ} {hn : n ≤ C.k}
  {Z Λ : Finset (Site C.size)}

end CubeTestParams

variable [NeZero N]

/-- **The averages of the background of the box are near `1`** (Core, `prop:box-general`(iii), the
first statement; its proof, by `cor:axial-straight`): there are numbers `C_s ≥ 1` and `c_s > 0`,
depending on `G`, `r_G` and `L` only, with the following property.  Let `Λ ⊂ Z` be regions of
`prop:free-data`, `V` a field of `T^{(n)}` at which `U_{n,Z}` is defined, for the transports `ax` or
`m`, with `U_{n,Z}(V) ∈ 𝔘_Z(α)`, `α ≤ c_s`, and `‖V(b) - 1‖ ≤ δ` on the bonds in `Λ`.  Then the
averages `M^i(U)`, `i ≤ n`, of every continuation `U` of `U_{n,Z}(V)` differ from `1` by at most
`C_sα + δ` on the bonds in `Λ`. -/
theorem exists_norm_fieldAverage_freeMinimiser_sub_one_le (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) : ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ (K : MinimiserConstants G r L)
      (C : CubeSystem), C.L = L → 28 ≤ C.L → ∀ (eMc : ℕ) (heMc : eMc ≤ C.mT), eMc ≤ C.eM₂ →
      K.M₁ ≤ C.L ^ eMc → ∀ (t : RetainedGauge.TransportRule) (n : ℕ) (hn : n ≤ C.k)
      (Z Λ : Finset (Site C.size)), C.IsFreeDataRegion n hn Z Λ → ∀ (V : GField G (C.cellNum n)),
      (K.cubeTestParams hr hG C eMc heMc).IsFreeDefined
        (TransportRule.ofRetained C.toScales hr hG t) n hn Z V →
      ∀ (F : GField G C.size), SupportField.restrict Z F =
        (K.cubeTestParams hr hG C eMc heMc).freeMinimiser
          (TransportRule.ofRetained C.toScales hr hG t) n hn Z V →
      ∀ (α δ : ℝ), 0 ≤ α → α ≤ cs → 0 ≤ δ →
      SupportField.restrict Z F ∈
        regularFields ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z) Z hG α →
      (∀ b ∈ C.bondsWithin n hn Λ, ‖((V b.1 b.2 : GLN) : Mat) - 1‖ ≤ δ) →
      ∀ (i : ℕ) (hi : i ≤ C.k), i ≤ n → ∀ b ∈ C.bondsWithin i hi Λ,
        ‖((fieldAverage C.toScales hr i hi F b.1 b.2 : GLN) : Mat) - 1‖ ≤ Cs * α + δ := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ :=
    exists_bondDeviation_fieldAverage_straightExt_le_of_mem_constraintSet hr hG L
  refine ⟨Cs, hCs, cs, hcs, fun K C hL h28 eMc heMc hM₂ hM₁ t n hn Z Λ hR V hd F hF α δ hα hαc hδ
    hreg hV i hi hin b hb ↦ ?_⟩
  set P := K.cubeTestParams hr hG C eMc heMc with hP
  obtain ⟨hmin, hax⟩ := CubeTestParams.freeMinimiser_spec hd
  rw [← hF] at hmin hax
  have hΛc : (C.cells n hn).IsUnion Λ := hR.isUnion_box.of_dvd (C.cells_side_dvd_pi hn)
  have hΛΩ : Λ ⊆ Z ∩ ((P.freeSeq n hn Z).Ω n \ (P.freeSeq n hn Z).Ω (n + 1)) := fun x hx ↦
    mem_inter.2 ⟨hR.subset hx, mem_sdiff.2 ⟨hR.siteNbhd_subset_freeSeq_Ω P h28 hM₂ hM₁
      (mem_siteNbhd.2 ⟨x, hx, (Blocks.dinf_self x).trans_le (Nat.zero_le _)⟩), by simp⟩⟩
  have hΩ : (P.freeSeq n hn Z).Ω 1 ⊆ Z := minimalSeq_Ω_one_subset
  have key := H (S := C.toScales) hL t (P.freeSeq n hn Z) hΩ hα hαc _ ⟨hreg, hmin.1.2⟩ hax hn
    (A := V) (fun c _ _ _ ↦ by rw [cubeData_self]) hin b
    (hΛΩ (Scales.mem_bondsWithin.1 hb).1) (hΛΩ (Scales.mem_bondsWithin.1 hb).2)
  rw [bondDeviation_le_ofReal_iff_norm_sub_le (by positivity)] at key
  have hs := norm_fieldAverage_straightExt_sub_one_le hr hn hΛc hδ hV hin hb
  have hcell := C.bondCells_subset hi (hΛc.of_dvd (C.cells_side_dvd_cells hi hn hin))
    (Scales.mem_bondsWithin.1 hb).1 (Scales.mem_bondsWithin.1 hb).2
  have hFb : fieldAverage C.toScales hr i hi F b.1 b.2 = fieldAverage C.toScales hr i hi
      ((SupportField.restrict Z F).extend (cubeData C hr n hn V).background) b.1 b.2 :=
    fieldAverage_apply_congr_of_bondCells _ hr hi b fun μ x hx hx' ↦
      (SupportField.extend_of_mem _ (SupportField.restrict Z F) (mem_bondsIn.2
        ⟨hR.subset (hcell hx), hR.subset (hcell hx')⟩)).symm
  rw [hFb]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add key hs)

end CoreLean.WilsonLoop
