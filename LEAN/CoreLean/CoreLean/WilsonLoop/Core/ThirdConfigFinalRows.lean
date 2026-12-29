module

public import CoreLean.WilsonLoop.Core.ThirdConfigGauge
public import CoreLean.WilsonLoop.Core.ChainMembers
public import CoreLean.WilsonLoop.Core.ReferenceGauge
public import CoreLean.WilsonLoop.Core.LumpedActionFirstOrder

/-!
# Exceptional bonds of the third configuration

## Main statements

* `IsThirdExponentBond.mem_old_layer` places each exceptional row on the old sequence.
* `IsThirdExponentBond.box_or_stage` separates the stage supports from the box rows
  and tests both ends of a box row against the nine-unit neighbourhood.
* `IsThirdExponentBond.comparison_of_far_end` covers far boxes and crossings.
* `IsThirdExponentBond.comparison_surface` treats two near ends.
* `IsStageFrameBounds.comparison` compares the full and cut-off stage averages.

## Implementation notes

An end on the far side of a crossing forces both blocks outside the eight-unit
neighbourhood. At scales coarser than the old order this follows instead from the
separation of the old domains from the hole.

## References

Core `prop:third-configuration` (ii), cases (2) and (4), `eq:second-trivial`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports

namespace Label.AreSmallOld

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}

local notation "mc" => CubeTestParams.eMc
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "hₛ" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "old" => chainOldSeq h𝒳 hL
local notation "near₈" => siteNbhd hole (8 * C.L ^ mc * C.L ^ hₛ)
local notation "near₉" => siteNbhd hole (9 * C.L ^ mc * C.L ^ hₛ)
local notation "leftEnd" => CubeGrid.centre (C.cells i hi) (Prod.snd b)
local notation "rightEnd" => CubeGrid.centre (C.cells i hi)
  (Prod.snd b + unit _ (Prod.fst b))

namespace IsThirdExponentBond

/-- A row of the label excluded from every stage is also a row of the old sequence
(Core `prop:third-configuration` (ii)). -/
theorem mem_old_layer (H : h𝒳.IsThirdExponentBond hL χ i hi b) :
    b ∈ (old).layerBonds i hi := by
  refine h𝒳.mem_layerBonds_chainOldSeq_of_label hL H.1 fun X hX hb ↦ ?_
  by_cases hin : i < n
  · by_cases hh : hₛ ≤ i
    · refine H.2.1 hin hh X hX (mem_stageFineBonds.2 ⟨hb, ?_⟩)
      obtain ⟨-, hl, hr⟩ := (DomainSeq.mem_layerBonds _).1 H.1
      exact fun h ↦ (Scales.mem_bondsMeeting.1 h).elim hl hr
    simp [stageDomain_eq_empty_of_lt (lt_of_not_ge hh)] at hb
  simp [stageDomain_eq_empty_of_le (le_of_not_gt hin)] at hb

/-- At every scale above `h`, both blocks of an exceptional row miss the
nine-unit neighbourhood in `prop:third-configuration` (ii). -/
theorem notMem_of_oldOrder_lt (H : h𝒳.IsThirdExponentBond hL χ i hi b)
    (hh : hₛ < i) {x : Site C.size} (hx : x ∈ C.bondCells hi b) : x ∉ near₉ := by
  intro hn
  obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hn
  have hsep := h𝒳.distGE_chainNbhd_chainOldΩ_of_lt hL hh w hw
  have hl := ((DomainSeq.mem_layerBonds _).1 H.mem_old_layer).1
  have hdist : C.M * C.L ^ (i - 1) ≤ 9 * C.L ^ mc * C.L ^ hₛ + 2 * C.L ^ i := by
    have key {y} (hy : y ∈ ℓ.chainOldΩ P.toOperationParams 𝒳 i)
        (hd : y ∈ C.bondCells hi b) := ((hsep y hy).trans (Nat.sub_le _ _)).trans
      ((dinf_triangle w x y).trans (Nat.add_le_add ((dinf_comm w x).le.trans hxw)
        (Scales.dinf_le_two_mul_of_mem_bondCells hx hd)))
    exact hl.elim (fun h ↦ key h (C.centre_mem_bondCells_left hi b))
      (fun h ↦ key h (C.centre_mem_bondCells_right hi b))
  have hpow : 28 * (C.L ^ mc * C.L ^ i) ≤ C.M * C.L ^ (i - 1) := by
    calc
      _ ≤ C.L * (C.L ^ mc * C.L ^ i) := Nat.mul_le_mul_right _ hL
      _ = C.L ^ (mc + 2) * C.L ^ (i - 1) := by
        rw [← pow_add, ← pow_succ', ← pow_add]
        congr 1
        omega
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right C.L_pos
        𝔫.toBoundaryParams.eMc_add_two_le)
  have hu := Nat.mul_le_mul_left (C.L ^ mc) (Nat.pow_le_pow_right C.L_pos hh.le)
  have hv := Nat.le_mul_of_pos_left (C.L ^ i) (pow_pos C.L_pos mc)
  have := pow_pos C.L_pos i
  rw [mul_assoc] at hdist
  omega

/-- If either end is outside nine units then the cut-off of the surface field
vanishes throughout both blocks. This includes either orientation of a crossing. -/
theorem blocks_outside (H : h𝒳.IsThirdExponentBond hL χ i hi b)
    (hf : leftEnd ∉ near₉ ∨ rightEnd ∉ near₉)
    {x : Site C.size} (hx : x ∈ C.bondCells hi b) : x ∉ near₈ := by
  intro hx'
  by_cases ht : hₛ < i
  · exact H.notMem_of_oldOrder_lt (𝔫 := 𝔫) ht hx (siteNbhd_mono Subset.rfl
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 8 ≤ 9))) hx')
  have hm : 2 ≤ C.L ^ mc := (show 2 ≤ C.L by omega).trans
    (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _)
  have he : 8 * C.L ^ mc * C.L ^ hₛ + 2 * C.L ^ i ≤ 9 * C.L ^ mc * C.L ^ hₛ := by
    have := Nat.mul_le_mul hm (Nat.pow_le_pow_right C.L_pos (le_of_not_gt ht))
    rw [mul_assoc, mul_assoc 9]
    omega
  have key {z} (hz : z ∈ C.bondCells hi b) : z ∈ near₉ :=
    mem_siteNbhd_of_dinf_le hx' (Scales.dinf_le_two_mul_of_mem_bondCells hx hz) he
  exact hf.elim (fun h ↦ h (key (C.centre_mem_bondCells_left hi b)))
    (fun h ↦ h (key (C.centre_mem_bondCells_right hi b)))

variable (𝔫) in
/-- The split of `prop:third-configuration` (ii). A cell meeting a stage support
takes priority, including for box bonds. Otherwise the alternatives are a far
box, a crossing (either orientation), and two near ends. -/
theorem box_or_stage (H : h𝒳.IsThirdExponentBond hL χ i hi b) :
    (∃ X ∈ 𝒳, ∃ z ∈ C.bondCells hi b, χ X z ≠ 0) ∨
    ((∀ X ∈ 𝒳, ∀ z ∈ C.bondCells hi b, χ X z = 0) ∧
      i < n ∧ (∃ X, ∃ hX : X ∈ 𝒳, b ∈ (h𝒳 X hX).boxBonds hL i hi) ∧
      ((leftEnd ∉ near₉ ∧ rightEnd ∉ near₉) ∨
        i = hₛ ∧ ((leftEnd ∈ near₉ ∧ rightEnd ∉ near₉) ∨
          (leftEnd ∉ near₉ ∧ rightEnd ∈ near₉) ∨ (leftEnd ∈ near₉ ∧ rightEnd ∈ near₉)))) := by
  by_cases hm : ∃ X ∈ 𝒳, ∃ z ∈ C.bondCells hi b, χ X z ≠ 0
  · exact .inl hm
  obtain ⟨hi', hb⟩ := H.2.2.resolve_right hm
  refine .inr ⟨fun X hX z hz ↦ by_contra fun h ↦ hm ⟨X, hX, z, hz, h⟩, hi', hb, ?_⟩
  obtain ⟨X, hX, hbX⟩ := hb
  have hh : hₛ ≤ i := (h𝒳 X hX).oldOrder_le_of_mem_boxBonds hL hbX
  rcases eq_or_lt_of_le hh with he | ht
  · have he' := he.symm
    by_cases hl : leftEnd ∈ near₉ <;> by_cases hr : rightEnd ∈ near₉ <;> tauto
  exact .inl ⟨H.notMem_of_oldOrder_lt ht (C.centre_mem_bondCells_left hi b),
    H.notMem_of_oldOrder_lt ht (C.centre_mem_bondCells_right hi b)⟩

variable {F : ThirdSurfaceFields N C} {K : Finset (Site C.size)} {d₂ : Form1 N C.size}
  {k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {kX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {aX : Finset (C.pi n ℓ.ord_le).Idx → Form1 N C.size}
  {V : ComplexData N C.toScales} {W₂ : Config N C.size}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "inner₁" => thirdInner (ℓ := ℓ) (P := P) (𝒳 := 𝒳) 𝔫 F K d₂ χ aX
local notation "h₁" => thirdTransform h𝒳 hL mc (ThirdSurfaceFields.gauge F)
  (ThirdSurfaceFields.v F) χ kX k₂
local notation "W₁" => expMul (C.spacing 0 : ℂ) inner₁ W₂

/-- The two averages agree in case (2) of `prop:third-configuration` if at least
one end is far. Only the starting sites of bonds in the two cells matter. -/
theorem average_eq_of_far_end (H : h𝒳.IsThirdExponentBond hL χ i hi b)
    (hθ : IsHoleCutoff C.toScales mc hₛ hole F.θ)
    (hχ : ∀ X ∈ 𝒳, ∀ z ∈ C.bondCells hi b, χ X z = 0)
    (hf : leftEnd ∉ near₉ ∨ rightEnd ∉ near₉) :
    C.complexAverages W₁ i b.1 b.2 = C.complexAverages W₂ i b.1 b.2 := by
  rw [Scales.complexAverages_of_le _ hi, Scales.complexAverages_of_le _ hi]
  refine Scales.complexAverage_congr fun d hd ↦ ?_
  have hz := (mem_bondsIn.1 hd).1
  rw [expMul, thirdInner_eq_zero hθ (H.blocks_outside hf hz)
    (fun X hX ↦ hχ X hX d.2 hz), smul_zero, expU_zero, one_mul]

/-- The change from `k₂` to the actual transformation of the third link on either
end of a box row off the stage supports. The factor is one at a far end. -/
theorem box_end (H : h𝒳.IsThirdExponentBond hL χ i hi b)
    {x : Site C.size} (hx : x = leftEnd ∨ x = rightEnd)
    (hχ : ∀ X ∈ 𝒳, χ X x = 0) {p : ℝ} (hp : 0 ≤ p) (hs : p ≤ 1 / 2)
    (hnear : x ∈ near₉ → F.v x ∈ G.carrier ∧ IsThirdRowFactor G p (F.gauge x) ∧
      ∃ g, k₂ x = F.v x * g⁻¹ ∧ IsThirdRowFactor G p g) :
    IsThirdRowFactor G (6 * p) (k₂ x * ((h₁) x)⁻¹) := by
  by_cases hn : x ∈ near₉
  · obtain ⟨hv, hw, g, hg, hb⟩ := hnear hn
    exact .crossing hv hg (by rw [thirdTransform, ite_eq_left hn]) hb hw hs
  have hbc : bc (old).toDomSeq x = x := by
    obtain ⟨hl, hr⟩ := (old).bc_centre_of_mem_layerBonds H.mem_old_layer
    rcases hx with rfl | rfl
    exacts [hl, hr]
  have hem : ¬ ∃ X ∈ 𝒳, χ X x ≠ 0 := by
    rintro ⟨X, hX, hc⟩
    exact hc (hχ X hX)
  rw [thirdTransform, ite_eq_right hn, dite_eq_right hem, hbc, mul_inv_cancel]
  exact .one G (by positivity)

/-- Case (2) with a far end in `prop:third-configuration` (ii), from
`eq:second-trivial` and the datum of `prop:box-pair` (iv). Take `p = 0` for
two far ends. For a crossing only the near end requires bounds on `κ₁` and `g₂`,
and the layer in the first term is `h` by `box_or_stage`. -/
theorem comparison_of_far_end (H : h𝒳.IsThirdExponentBond hL χ i hi b)
    (hθ : IsHoleCutoff C.toScales mc hₛ hole F.θ)
    (hχ : ∀ X ∈ 𝒳, ∀ z ∈ C.bondCells hi b, χ X z = 0)
    (hf : leftEnd ∉ near₉ ∨ rightEnd ∉ near₉)
    (htriv : k₂ leftEnd * C.complexAverages W₂ i b.1 b.2 * (k₂ rightEnd)⁻¹ = 1)
    (hk : k₂ leftEnd ∈ G.complexified ⊔ G.carrier)
    (hAd : ∀ M : Mat, ‖Ad (k₂ leftEnd)⁻¹ M‖ ≤ 2 * ‖M‖)
    (hG : G.LieInput) {B : Mat} {V₀ : GLN} {ς δ p : ℝ}
    (hV : V i b.1 b.2 = expU (Complex.I • B) * V₀)
    (hB : B ∈ G.lieC) (hn : ‖B‖ ≤ δ) (hd : δ ≤ 1 / 2)
    (hv : IsThirdRowFactor G (ς * (C.spacing i / C.spacing n)) V₀)
    (hp : 0 ≤ p) (hs : p ≤ 1 / 2)
    (hnear : ∀ x, x = leftEnd ∨ x = rightEnd → x ∈ near₉ →
      F.v x ∈ G.carrier ∧ IsThirdRowFactor G p (F.gauge x) ∧
        ∃ g, k₂ x = F.v x * g⁻¹ ∧ IsThirdRowFactor G p g) :
    IsThirdRowComparison G (max (2 * (ς * (C.spacing i / C.spacing n) + δ)) (6 * p))
      (V.transform (fun x ↦ ((h₁) x)⁻¹) i b.1 b.2) (C.complexAverages W₁ i b.1 b.2) := by
  rw [H.average_eq_of_far_end hθ hχ hf, ComplexData.transform, dite_eq_left hi, inv_inv, hV]
  have key (x) (hx : x = leftEnd ∨ x = rightEnd) (hz : x ∈ C.bondCells hi b) :=
    H.box_end (kX := kX) hx (fun X hX ↦ hχ X hX _ hz) hp hs (hnear x hx)
  exact .of_second_trivial htriv hk hAd
    ((key _ (.inl rfl) (C.centre_mem_bondCells_left hi b)).mono (le_max_right _ _))
    ((key _ (.inr rfl) (C.centre_mem_bondCells_right hi b)).mono (le_max_right _ _))
    ((IsThirdRowFactor.box_datum hG hB hn hd hv).mono (le_max_left _ _))

end IsThirdExponentBond

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {F : ThirdSurfaceFields N C} {Y : Finset (C.pi n ℓ.ord_le).Idx}
  {d₂ : Form1 N C.size} {k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {kX eX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {aX : Finset (C.pi n ℓ.ord_le).Idx → Form1 N C.size}
  {V : ComplexData N C.toScales} {W₂ : Config N C.size}
  {KE δ ϑ δn δmax : ℝ} {δ' : ℕ → ℝ}
  {ω : Finset (C.pi n ℓ.ord_le).Idx → ℝ}
  {D : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {d : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℕ → ℝ}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {U : GField G C.size}

local notation "K₂" => Label.thirdSurface ℓ P 𝒳 Y
local notation "inner₁" => thirdInner (ℓ := ℓ) (P := P) (𝒳 := 𝒳) 𝔫 F K₂ d₂ χ aX
local notation "h₁" => thirdTransform h𝒳 hL mc (ThirdSurfaceFields.gauge F)
  (ThirdSurfaceFields.v F) χ kX k₂
local notation "W₁" => expMul (C.spacing 0 : ℂ) inner₁ W₂
local notation "σ" => chainWidth C n (ROperationParams.toOperationParams P)
local notation "stage" => IsStageFrameBounds h𝒳 hL 𝔫 aX k₂ kX eX KE δ ϑ δn δmax δ' ω D d
  (GField.toConfig U) X
local notation "zone" => siteNbhd (componentInterior ℓ X 2) (3 * C.L ^ n)

namespace IsStageFrameBounds

/-- The stage endpoint in case (4) of `prop:third-configuration`. Only at a
centre where the cut-off is zero is the error of `lem:stage-frame` charged.
This is a pointwise test, as in `thirdTransform`. -/
theorem row_end (H : stage) (hX : X ∈ 𝒳) {x : Site C.size}
    (hdet : x ∈ detB ℓ.toDomainSeq.toDomSeq) (hx : x ∈ zone) (hfar : x ∉ near₉)
    (hσ : ∀ z ∈ hole, σ ≤ 2 * dinf x z)
    (hχ : ∀ Z ∈ 𝒳, χ Z x ≠ 0 → Z = X) {p : ℝ} (hp : 0 ≤ p)
    (he : χ X x = 0 → eX X x ∈ G.complexified ⊔ G.carrier ∧
      KE * (δn + (old).spacingAt x / C.spacing n *
        Real.exp (-(1 / 2) * δ * D X x) * ϑ + P.depth * δmax) + ω X ≤ p) :
    IsThirdRowFactor G p (((h₁) x)⁻¹ * kX X x) := by
  rw [thirdTransform, ite_eq_right hfar]
  split
  · rename_i hex
    rw [hχ _ hex.choose_spec.1 hex.choose_spec.2, inv_mul_cancel]
    exact .one G hp
  · rename_i hn
    obtain ⟨hm, hb⟩ := he (by_contra fun h ↦ hn ⟨X, hX, h⟩)
    rw [H.gauge_eq x hdet hx hfar, inv_mul_cancel_left]
    exact ⟨hm, (H.error_le x hdet hx hfar hσ).trans hb⟩

/-- Stage sites at half the collar width are outside both surface cut-offs
in `eq:third-objects`. -/
theorem outside_surface {x : Site C.size} (hσ : ∀ z ∈ hole, σ ≤ 2 * dinf x z)
    (hL : 28 ≤ C.L) : x ∉ near₉ ∧ x ∉ K₂ := by
  have hm : 14 ≤ C.L ^ mc := (by omega : 14 ≤ C.L).trans
    (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _)
  obtain ⟨hu, hmc, hw⟩ := thirdPair_numbers (C := C) n P (by omega) hm
    𝔫.toBoundaryParams.eMc_add_two_le
  constructor
  · intro hn
    obtain ⟨z, hwz, hd⟩ := mem_siteNbhd.1 hn
    have := hσ z hwz
    rw [mul_assoc] at hd
    omega
  · intro hn
    obtain ⟨z, hwz, hd⟩ := mem_siteNbhd.1 (mem_inter.1 (mem_inter.1 hn).2).1
    have := hσ z hwz
    omega

/-- On the two blocks of a stage row the actual third move is the cut-off
stage move. Both its size and the size of the full move are bounded by the
same local majorant of `lem:stage-frame` (ii). -/
theorem row_moves (H : stage) (hX : X ∈ 𝒳) {t : ℝ}
    (hz : ∀ x ∈ C.bondCells hi b, x ∈ zone ∧ (∀ z ∈ hole, σ ≤ 2 * dinf x z) ∧
      x ∈ (C.pi n ℓ.ord_le).unionSites X)
    (hχ : ∀ x ∈ C.bondCells hi b, χ X x ∈ Set.Icc (0 : ℝ) 1)
    (ha : ∀ c ∈ bondsIn (C.bondCells hi b), aX X c.1 c.2 ∈ G.lieC)
    (ht : ∀ x ∈ C.bondCells hi b, stageFieldBound C n KE δ ϑ δn δ'
      (ℓ.toDomainSeq.toDomSeq.sc x) ((old).spacingAt x) (D X x) (d X x) (ω X) ≤ t)
    (c : Fin 4 × Site C.size) (hc : c ∈ bondsIn (C.bondCells hi b)) :
    inner₁ c.1 c.2 = (χ X c.2 : ℂ) • aX X c.1 c.2 ∧
    ℓ.toDomainSeq.spacingAt c.2 * ‖aX X c.1 c.2‖ ≤ t ∧
    inner₁ c.1 c.2 ∈ G.lieC ∧ ℓ.toDomainSeq.spacingAt c.2 * ‖inner₁ c.1 c.2‖ ≤ t := by
  obtain ⟨hx, hy⟩ := mem_bondsIn.1 hc
  obtain ⟨hxz, hxσ, hxX⟩ := hz _ hx
  have far {x} (h : x ∈ C.bondCells hi b) : x ∉ near₉ :=
    (outside_surface (Y := Y) (𝔫 := 𝔫) (hz _ h).2.1 hL).1
  have hn : c ∉ bondsIn K₂ := fun h ↦
    (outside_surface (𝔫 := 𝔫) hxσ hL).2 (mem_bondsIn.1 h).1
  have hbX : c ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X) :=
    mem_bondsIn.2 ⟨hxX, (hz _ hy).2.2⟩
  have heq : inner₁ c.1 c.2 = (χ X c.2 : ℂ) • aX X c.1 c.2 := by
    rw [thirdInner, ite_eq_right (show (c.1, c.2) ∉ bondsIn K₂ from hn),
      ite_eq_left ⟨far hx, far hy⟩]
    split
    · rename_i hex
      have he : hex.choose = X := eq_of_mem_unionSites_of_mem_largeComponents
        (h𝒳 _ hex.choose_spec.1).mem_largeComponents (h𝒳 X hX).mem_largeComponents
        (mem_bondsIn.1 hex.choose_spec.2.2).1 hxX
      rw [he]
    · rename_i he
      have eq : χ X c.2 = 0 := by_contra fun h ↦ he ⟨X, hX, h, hbX⟩
      simp [eq]
  have hsize := (mul_norm_le_unitNorm (ℓ.toDomainSeq.spacingAt_pos c.2).le c.1).trans
    ((H.field_le c.2 hxz hxσ).trans (ht _ hx))
  refine ⟨heq, hsize, ?_⟩
  rw [heq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hχ _ hx).1]
  exact ⟨(G.lieCSubmodule 𝔫.cubeTest.hG).smul_mem (χ X c.2 : ℂ) (ha c hc),
    (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) (hχ _ hx).2)
    (ℓ.toDomainSeq.spacingAt_pos _).le).trans hsize⟩

variable [NeZero N] [CompactSpace G.carrier]

local notation "bounds" => IsThirdRowComparison.exists_stage_average
  (CubeTestParams.hr (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)))
  (CubeTestParams.hG (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))) C.L
local notation "radius" => Exists.choose bounds
local notation "coeff" => Exists.choose (And.right (Exists.choose_spec bounds))

/-- The stage comparison in `prop:third-configuration` (ii) for a gauge
selected by the nonzero set of `ψ`. Only the field uses the values of `χ`. -/
theorem comparison_on {ψ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
    (H : stage) (hX : X ∈ 𝒳)
    (hb : h𝒳.IsThirdExponentBond hL χ i hi b)
    {S : Finset (Site C.size)} {α t p : ℝ} {A : Form1 N C.size} {cX : Config N C.size}
    (hm : 2 ≤ C.mT) (hα : 0 ≤ α) (hc : α ≤ radius)
    (hU : SupportField.restrict S U ∈ regularFields ℓ.toDomainSeq S 𝔫.cubeTest.hG α)
    (hS : C.bondCells hi b ⊆ S)
    (hW : EqOnBondsIn (C.bondCells hi b) W₂ (expMul (C.spacing 0 : ℂ) A U.toConfig))
    (hA : ∀ c ∈ bondsIn (C.bondCells hi b), A c.1 c.2 ∈ G.lieC ∧
      ℓ.toDomainSeq.spacingAt c.2 * ‖A c.1 c.2‖ ≤ radius)
    (hV : V i b.1 b.2 = C.complexAverage i hi cX b.1 b.2)
    (hframe : EqOnBondsIn (C.bondCells hi b) cX
      ((expMul (C.spacing 0 : ℂ) (aX X) W₂).gauge (kX X)))
    (hz : ∀ x ∈ C.bondCells hi b, x ∈ zone ∧ (∀ z ∈ hole, σ ≤ 2 * dinf x z) ∧
      x ∈ (C.pi n ℓ.ord_le).unionSites X)
    (hχ : ∀ x ∈ C.bondCells hi b, χ X x ∈ Set.Icc (0 : ℝ) 1)
    (ha : ∀ c ∈ bondsIn (C.bondCells hi b), aX X c.1 c.2 ∈ G.lieC)
    (ht : ∀ x ∈ C.bondCells hi b, stageFieldBound C n KE δ ϑ δn δ'
      (ℓ.toDomainSeq.toDomSeq.sc x) ((old).spacingAt x) (D X x) (d X x) (ω X) ≤ t)
    (ht₀ : 0 ≤ t) (hs : t ≤ radius) (hp : 0 ≤ p)
    (hdis : ∀ x ∈ C.bondCells hi b, ∀ Z ∈ 𝒳, ψ Z x ≠ 0 → Z = X)
    (he : ∀ x, x = leftEnd ∨ x = rightEnd → ψ X x = 0 →
      eX X x ∈ G.complexified ⊔ G.carrier ∧
        KE * (δn + (old).spacingAt x / C.spacing n *
          Real.exp (-(1 / 2) * δ * D X x) * ϑ + P.depth * δmax) + ω X ≤ p) :
    IsThirdRowComparison G (max (coeff * t) p)
      (V.transform (fun x ↦ (thirdTransform h𝒳 hL mc F.gauge F.v ψ kX k₂ x)⁻¹) i b.1 b.2)
      (C.complexAverages W₁ i b.1 b.2) := by
  obtain ⟨-, applyAvg⟩ := (bounds).choose_spec.2.choose_spec
  have hav (I : Form1 N C.size) := applyAvg (S := C.toScales) rfl hm ℓ.toDomainSeq
    C.two_mul_L_le_mul_pow_eM hα hc hU (i := i) (hi := hi) (b := b)
    (Scales.mem_bondsMeeting.2 ((DomainSeq.mem_layerBonds _).1 hb.1).1) hS (I := I) ht₀ hs hW hA
  have moves := H.row_moves (F := F) (Y := Y) (d₂ := d₂) hX hz hχ ha ht
  obtain ⟨hm', had, hfull⟩ := hav (aX X)
    fun c hc ↦ ⟨ha c hc, (moves c hc).2.1⟩
  have hcut := (hav inner₁ fun c hc ↦ (moves c hc).2.2).2.2
  have hend (x) (h : x = leftEnd ∨ x = rightEnd) (hx : x ∈ C.bondCells hi b)
      (hbc : bc ℓ.toDomainSeq.toDomSeq x = x) :
      IsThirdRowFactor G (max (coeff * t) p)
        ((thirdTransform h𝒳 hL mc F.gauge F.v ψ kX k₂ x)⁻¹ * kX X x) := by
    have hf := (outside_surface (Y := Y) (𝔫 := 𝔫) (hz _ hx).2.1 hL).1
    exact (H.row_end hX ((mem_detB_iff_bc_eq _ _).2 hbc) (hz _ hx).1 hf (hz _ hx).2.1
      (hdis _ hx) hp (he x h)).mono (le_max_right _ _)
  obtain ⟨hl, hr⟩ := ℓ.toDomainSeq.bc_centre_of_mem_layerBonds hb.1
  rw [ComplexData.transform, dite_eq_left hi, inv_inv, Scales.complexAverages_of_le _ hi]
  refine .of_stage ?_ hm' had (hend _ (.inl rfl) (C.centre_mem_bondCells_left hi b) hl)
    (hend _ (.inr rfl) (C.centre_mem_bondCells_right hi b) hr)
    (hfull.mono (le_max_left _ _)) (hcut.mono (le_max_left _ _))
  rw [hV, Scales.complexAverage_congr hframe, Scales.complexAverage_gauge, Config.gauge]
  rfl

/-- Case (4) of `prop:third-configuration` (ii), on a pair of blocks in the
range of `lem:stage-frame` (ii). The datum is the average of the stage configuration
`cX` on this bond. The frame identity for `cX` is stated separately since
`IsStageFrameBounds` contains only the estimates. The two local costs are a
majorant `t` of the field estimate on the cells and `p` of the errors at the
ends where the pointwise cut-off vanishes. -/
theorem comparison (H : stage) (hX : X ∈ 𝒳)
    (hb : h𝒳.IsThirdExponentBond hL χ i hi b)
    {S : Finset (Site C.size)} {α t p : ℝ} {A : Form1 N C.size} {cX : Config N C.size}
    (hm : 2 ≤ C.mT) (hα : 0 ≤ α) (hc : α ≤ radius)
    (hU : SupportField.restrict S U ∈ regularFields ℓ.toDomainSeq S 𝔫.cubeTest.hG α)
    (hS : C.bondCells hi b ⊆ S)
    (hW : EqOnBondsIn (C.bondCells hi b) W₂ (expMul (C.spacing 0 : ℂ) A U.toConfig))
    (hA : ∀ c ∈ bondsIn (C.bondCells hi b), A c.1 c.2 ∈ G.lieC ∧
      ℓ.toDomainSeq.spacingAt c.2 * ‖A c.1 c.2‖ ≤ radius)
    (hV : V i b.1 b.2 = C.complexAverage i hi cX b.1 b.2)
    (hframe : EqOnBondsIn (C.bondCells hi b) cX
      ((expMul (C.spacing 0 : ℂ) (aX X) W₂).gauge (kX X)))
    (hz : ∀ x ∈ C.bondCells hi b, x ∈ zone ∧ (∀ z ∈ hole, σ ≤ 2 * dinf x z) ∧
      x ∈ (C.pi n ℓ.ord_le).unionSites X)
    (hχ : ∀ x ∈ C.bondCells hi b, χ X x ∈ Set.Icc (0 : ℝ) 1)
    (ha : ∀ c ∈ bondsIn (C.bondCells hi b), aX X c.1 c.2 ∈ G.lieC)
    (ht : ∀ x ∈ C.bondCells hi b, stageFieldBound C n KE δ ϑ δn δ'
      (ℓ.toDomainSeq.toDomSeq.sc x) ((old).spacingAt x) (D X x) (d X x) (ω X) ≤ t)
    (ht₀ : 0 ≤ t) (hs : t ≤ radius) (hp : 0 ≤ p)
    (hdis : ∀ x ∈ C.bondCells hi b, ∀ Z ∈ 𝒳, χ Z x ≠ 0 → Z = X)
    (he : ∀ x, x = leftEnd ∨ x = rightEnd → χ X x = 0 →
      eX X x ∈ G.complexified ⊔ G.carrier ∧
        KE * (δn + (old).spacingAt x / C.spacing n *
          Real.exp (-(1 / 2) * δ * D X x) * ϑ + P.depth * δmax) + ω X ≤ p) :
    IsThirdRowComparison G (max (coeff * t) p)
      (V.transform (fun x ↦ ((h₁) x)⁻¹) i b.1 b.2) (C.complexAverages W₁ i b.1 b.2) := by
  exact H.comparison_on (ψ := χ) hX hb hm hα hc hU hS hW hA hV hframe hz hχ ha ht ht₀ hs hp
    hdis he

end IsStageFrameBounds

namespace IsThirdExponentBond

local notation "T₁" => ThirdSurfaceFields.field F
local notation "a₂" => ThirdSurfaceFields.secondField F d₂
local notation "Ψ₁" => movedForm (C.spacing 0) T₁ (-a₂)
local notation "cut" => scaleForm (fun y ↦ ((ThirdSurfaceFields.θ F y) : ℂ)) Ψ₁
local notation "joined" => movedForm (C.spacing 0) cut a₂

private theorem move_mem (hg : G.LieInput) {A B : Form1 N C.size} {c : Fin 4 × Site C.size}
    (ha : A c.1 c.2 ∈ G.lieC) (hb : B c.1 c.2 ∈ G.lieC)
    (ha' : C.spacing 0 * ‖A c.1 c.2‖ < 1 / 4)
    (hb' : C.spacing 0 * ‖B c.1 c.2‖ < 1 / 4) :
    movedForm (C.spacing 0) A B c.1 c.2 ∈ G.lieC := by
  have h := twiceMovedForm_mem_lieC (S := C.toScales) hg
    (w := fun _ ↦ 1) (fun _ ↦ one_mem _) ha hb ha' hb'
  simpa only [twiceMovedForm, movedForm_apply, AdF1, inv_one, Ad_one] using h

/-- The joined move in the frame of the box in `eq:third-objects`. Its exponential
is the cut-off move on the second configuration even in the transition region. -/
theorem joined_move {c : Fin 4 × Site C.size} {t : ℝ}
    (hc : c ∈ bondsIn K₂) (hθ : F.θ c.2 ∈ Set.Icc (0 : ℝ) 1)
    (hW : W₂.gauge F.v c.1 c.2 = expMul (C.spacing 0 : ℂ) a₂ 1 c.1 c.2)
    (hT : T₁ c.1 c.2 ∈ G.lieC) (ha : a₂ c.1 c.2 ∈ G.lieC)
    (ht : C.spacing i * ‖T₁ c.1 c.2‖ ≤ t) (hd : C.spacing i * ‖a₂ c.1 c.2‖ ≤ t)
    (hs : t ≤ 1 / 1024) :
    (W₁).gauge F.v c.1 c.2 = expMul (C.spacing 0 : ℂ) joined 1 c.1 c.2 ∧
    joined c.1 c.2 ∈ G.lieC ∧ C.spacing i * ‖joined c.1 c.2‖ ≤ 10 * t := by
  have hi₀ := C.spacing_monotone (Nat.zero_le i)
  have small {Z : Mat} (h : C.spacing i * ‖Z‖ ≤ 4 * t) : C.spacing 0 * ‖Z‖ < 1 / 4 :=
    (mul_le_mul_of_nonneg_right hi₀ (norm_nonneg _)).trans_lt (h.trans_lt (by linarith))
  have ht₀ := (mul_nonneg (C.spacing_pos i).le (norm_nonneg _)).trans ht
  have hn : C.spacing i * ‖(-a₂) c.1 c.2‖ ≤ t := by simpa using hd
  have hneg : (-a₂) c.1 c.2 ∈ G.lieC := (G.lieCSubmodule 𝔫.cubeTest.hG).neg_mem ha
  have hΨ := move_mem (C := C) 𝔫.cubeTest.hG (c := c) hT hneg
    (small (ht.trans (by linarith))) (small (hn.trans (by linarith)))
  have hp := mul_norm_movedForm_le hi₀ ht hn (by linarith) (by linarith)
  have hcut : C.spacing i * ‖cut c.1 c.2‖ ≤ 4 * t := by
    rw [scaleForm_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hθ.1]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hθ.2)
      (C.spacing_pos _).le).trans (hp.trans (by linarith))
  have hmem : cut c.1 c.2 ∈ G.lieC :=
    (G.lieCSubmodule 𝔫.cubeTest.hG).smul_mem (F.θ c.2 : ℂ) hΨ
  have ha' := small (hd.trans (by linarith))
  refine ⟨?_, move_mem (C := C) 𝔫.cubeTest.hG (c := c) hmem ha (small hcut) ha',
    (mul_norm_movedForm_le hi₀ hcut hd (by linarith) (by linarith)).trans (by linarith)⟩
  have hAd : AdF1 F.v inner₁ c.1 c.2 = cut c.1 c.2 := by
    rw [AdF1, thirdInner, ite_eq_left hc, ThirdSurfaceFields.cutField]
    simp only [Pi.neg_apply, innerForm, neg_neg, scaleForm_apply, Ad_smul,
      ← Ad_mul, mul_inv_cancel, Ad_one]
  rw [← DirectAction.expMul_gauge', expMul, hAd, hW, expMul, expMul,
    expU_movedForm (small hcut) ha', mul_assoc]

variable [NeZero N] [CompactSpace G.carrier]

local notation "avgBounds" => IsThirdRowComparison.exists_surface G C.L

/-- Both ends near the hole in case (2) of `prop:third-configuration` (ii).
The blocks are in `K₂` and the bound is ten times the common field bound
times the constant of the relative average. -/
theorem comparison_surface {t : ℝ} {c₁ : Config N C.size}
    (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    (hm : 2 ≤ C.mT) (hi' : i ≤ hₛ)
    (hx : leftEnd ∈ (C.pi n ℓ.ord_le).unionSites Y) (ho : leftEnd ∉ hole)
    (hl : leftEnd ∈ near₉) (hr : rightEnd ∈ near₉)
    (hv : F.v leftEnd ∈ G.carrier) (hθ : IsHoleCutoff C.toScales mc hₛ hole F.θ)
    (hU : EqOnBondsIn K₂ c₁ ((expMul (C.spacing 0 : ℂ) T₁ 1).gauge F.gauge))
    (hW : EqOnBondsIn (C.bondCells hi b) (W₂.gauge F.v) (expMul (C.spacing 0 : ℂ) a₂ 1))
    (hT : ∀ c ∈ bondsIn K₂, T₁ c.1 c.2 ∈ G.lieC ∧ C.spacing i * ‖T₁ c.1 c.2‖ ≤ t)
    (ha : ∀ c ∈ bondsIn (C.bondCells hi b),
      a₂ c.1 c.2 ∈ G.lieC ∧ C.spacing i * ‖a₂ c.1 c.2‖ ≤ t)
    (ht : 0 ≤ t) (hs : t ≤ 1 / 1024) (hc : 10 * t ≤ (avgBounds).choose) :
    IsThirdRowComparison G ((avgBounds).choose_spec.2.choose * (10 * t))
      ((C.complexAverages c₁).transform (fun x ↦ ((h₁) x)⁻¹) i b.1 b.2)
      (C.complexAverages W₁ i b.1 b.2) := by
  have hm₀ : 14 ≤ C.L ^ mc := (by omega : 14 ≤ C.L).trans
    (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _)
  obtain ⟨hu, hm₁, hw⟩ := thirdPair_numbers (C := C) n P (by omega) hm₀
    𝔫.toBoundaryParams.eMc_add_two_le
  have hsx : 9 * C.L ^ mc * C.L ^ hₛ + 2 * C.L ^ i ≤ σ / 4 := by
    have := Nat.pow_le_pow_right C.L_pos hi'
    rw [mul_assoc]
    omega
  have hK : leftEnd ∈ K₂ := mem_inter.2 ⟨hx, mem_inter.2
    ⟨siteNbhd_mono Subset.rfl (by omega) hl,
      mem_siteNbhd.2 ⟨_, mem_compl.2 ho, by simp⟩⟩⟩
  have hsub : C.bondCells hi b ⊆ K₂ := fun x hz ↦ mem_thirdSurface_of_dinf_le h𝒳 hY hK ho hl
    (Scales.dinf_le_two_mul_of_mem_bondCells (C.centre_mem_bondCells_left hi b) hz) hsx
  have hj (c) (h : c ∈ bondsIn (C.bondCells hi b)) :=
    joined_move (χ := χ) (aX := aX) (𝔫 := 𝔫) (bondsIn_mono hsub h)
      (hθ.isUnitCutoff.mem_Icc c.2) (hW c h) (hT _ (bondsIn_mono hsub h)).1 (ha _ h).1
      (hT _ (bondsIn_mono hsub h)).2 (ha _ h).2 hs
  obtain ⟨-, H⟩ := (avgBounds).choose_spec.2.choose_spec
  refine H (S := C.toScales) rfl hm (hi := hi) (b := b) (A := T₁) (B := joined)
    (κ := F.gauge) (v := F.v) (by positivity) hc ?_ ?_ ?_ ?_ hv ?_ (fun c h ↦ (hj c h).2)
  · rw [← RetainedSmallField.SignedPerm.expMul_eq_moveC]
    exact hU.mono hsub
  · rw [← RetainedSmallField.SignedPerm.expMul_eq_moveC]
    exact fun c h ↦ (hj c h).1
  · rw [thirdTransform, ite_eq_left hl]
  · rw [thirdTransform, ite_eq_left hr]
  · intro c h
    obtain ⟨hc, he⟩ := hT c (bondsIn_mono hsub h)
    exact ⟨hc, he.trans (by linarith)⟩

end IsThirdExponentBond

end Label.AreSmallOld

end CoreLean.WilsonLoop
