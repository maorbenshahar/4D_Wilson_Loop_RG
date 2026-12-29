module

public import CoreLean.WilsonLoop.Core.AnchorReaction
public import CoreLean.WilsonLoop.Core.ConstructionPairField

/-!
# The source of a product of moves — layer profile

Core `prop:membership-moves`, first step. The two suprema in `lem:factor-field` control
the site norm on the extended domain of the first link. The weighted supremum uses the
localised distance. Its comparison with the distance of the new sequence lets us apply
`lem:move-sources`(i) without a modulus of the first differences.

* `DomainSeq.layerProfile` is the weight in `eq:excess-profile`.
* `Label.AreSmallOld.moveSource_le_of_factors` gives the first term of `eq:chain-sources`
  with the coefficient `ν₁ / 24` of the proof, including the empty product.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid

variable {N : ℕ}

/-- The factor multiplying the source constant in Core `lem:move-sources`(i). -/
def DomainSeq.layerProfile {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
    (D : DomainSeq S e he R) (n : ℕ) (r : ℕ → ℝ) (x : Site S.size) : ℝ :=
  2⁻¹ ^ (n - D.toDomSeq.sc x) * r (D.toDomSeq.sc x)

/-- The hypotheses on the radii and rate used by `lem:move-sources`(i) in the new sequence.
The width here is `27 M` in layer units. -/
structure HasMoveProfile (C : CubeSystem) (n : ℕ) (δ : ℝ) (r : ℕ → ℝ) : Prop where
  rate : 0 ≤ δ
  width : Real.log 4 ≤ δ / 2 * (27 * C.L ^ C.eM : ℕ)
  nonneg : ∀ i, 0 ≤ r i
  mono : ∀ i j, i ≤ j → j ≤ n → r i ≤ r j
  growth : ∀ i j, i < j → j ≤ n → r j ≤ 3 / 4 * 2 ^ (j - i) * r i

/-- Core `lem:factor-field`(i) supplies the growth in `lem:move-sources`(i). -/
theorem EvaluationRadii.IsValidForFactorField.hasMoveProfile {C : CubeSystem}
    {n : ℕ} {δ β₀ c : ℝ} {ρ : EvaluationRadii} (h : ρ.IsValidForFactorField β₀ c C.k)
    (hn : n ≤ C.k) (hβ : (1 + β₀) ^ 2 ≤ 2) (hδ : 0 ≤ δ)
    (hw : Real.log 4 ≤ δ / 2 * (27 * C.L ^ C.eM : ℕ))
    (hm : MonotoneOn ρ.ρ₀ (Set.Iic n)) : HasMoveProfile C n δ ρ.ρ₀ where
  rate := hδ
  width := hw
  nonneg i := (ρ.ρ₀_pos i).le
  mono i j hij hj := hm (hij.trans hj) hj hij
  growth i j hij hj := radius_le_of_sqrt (ρ.ρ₀_pos i).le hβ hij (by
    rw [Nat.cast_sub hij.le]
    exact h.growth i j hij (hj.trans hn))

/-- Read `eq:factor-field` at a single site. The corner condition includes the two
successive steps in the same direction needed for a diagonal first difference. -/
theorem IsFactorField.unitNorm_le {S : Scales} {ι : Type*} {G : GaugeGroup N}
    {U : Config N S.size} {X : Finset (Site S.size)} {A : ι → Form1 N S.size}
    {l : List ι} {n : ℕ} {r : ℕ → ℝ} {B : Form1 N S.size}
    (h : IsFactorField G U X A l n r B) {i : ℕ} (hi : i ≤ n) {x : Site S.size}
    (hx : ∀ μ κ, plaqCorners x μ κ ⊆ X) : unitNorm U B (S.spacing i) x ≤ r i := by
  refine le_trans ?_ (h.bound i hi)
  have ha := S.spacing_pos i
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ ha.le)
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  · refine (pi_norm_le_iff_of_nonneg (RetainedSmallField.supOn_nonneg
      (fun _ ↦ norm_nonneg _))).2 fun μ ↦ ?_
    refine RetainedSmallField.le_supOn (P := (· ∈ bondsIn X))
      (f := fun b ↦ ‖B b.1 b.2‖) (a := (μ, x)) ?_
    have hm := plaqCorners_subset_iff.1 (hx μ μ)
    exact mem_bondsIn.2 ⟨hm.1, hm.2.1⟩
  · refine (pi_norm_le_iff_of_nonneg (RetainedSmallField.supOn_nonneg
      (fun _ ↦ norm_nonneg _))).2 fun q ↦ ?_
    exact RetainedSmallField.le_supOn
      (P := fun p : Fin 4 × Fin 4 × Site S.size ↦ plaqCorners p.2.2 p.1 p.2.1 ⊆ X)
      (f := fun p ↦ ‖Dfw (S.spacing 0 : ℂ) U p.1 (B p.2.1) p.2.2‖)
      (a := (q.1, q.2, x)) (hx q.1 q.2)

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}

local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃)
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)
local notation "Dₙ" => chainNewSeq h𝒳 hL

/-- The rate of the first link gives a factor three for every source with the layer
profile (Core `lem:move-sources`(i)). The position can also be the end of a layer bond. -/
theorem decaySup_le_layerProfile {r : ℕ → ℝ} {σ : ℝ} (h : HasMoveProfile C n ν.rate r)
    (hσ : 0 ≤ σ) {ι : Type*} [Finite ι] {p : ι → Site C.size} {T : ι → Prop} {f : ι → ℝ}
    (hf : ∀ i, T i → f i ≤ σ * (Dₙ).layerProfile n r (p i)) (x : Site C.size) :
    (𝔖₃).D'.decaySup (ν.rate / 2) T p f x ≤ 3 * σ * (Dₙ).layerProfile n r x := by
  have hn := h𝒳.sc_le_of_Ω_subset hL (D := Dₙ) fun _ ↦ subset_rfl
  have hδ := h.rate
  have hx := h.nonneg ((Dₙ).toDomSeq.sc x)
  unfold DomainSeq.layerProfile at *
  rw [← mul_assoc]
  refine (DomainSeq.decaySup_le_iff (by positivity)).2 fun i hi ↦ ?_
  have hs := hf i hi
  rw [← mul_assoc] at hs
  have hd := DomainSeq.siteDist_le_of_Ω_subset (𝔖₃).Ω_subset x (p i)
  refine le_trans (mul_le_mul_of_nonneg_left hs (Real.exp_nonneg _)) ?_
  refine le_trans ?_ ((Dₙ).exp_mul_le_of_profile (by positivity) h.width h.nonneg h.mono
    h.growth hσ (hn x) (hn (p i)) le_rfl)
  have := h.nonneg ((Dₙ).toDomSeq.sc (p i))
  rw [neg_mul]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
    (neg_le_neg (mul_le_mul_of_nonneg_left hd (by positivity)))) (by positivity)

/-- **`lem:factor-field`(ii) on the neighbourhood of the first link** (Core, the proof of
`prop:boundary-fields`): the factor field on `Y₃^∼` satisfies `N(𝔄; y) ≤ r_{m(y)}` at the sites `y`
of `Y₃⁺`, with the unit of the new sequence. -/
theorem _root_.CoreLean.WilsonLoop.IsFactorField.unitNorm_le_of_mem_plusSites {r : ℕ → ℝ}
    {ι : Type*} {A : ι → Form1 N C.size} {l : List ι} {B : Form1 N C.size}
    (hB : IsFactorField G ((U₃).extend 1).toConfig (𝔖₃).X A l n r B) {y : Site C.size}
    (hy : y ∈ (𝔖₃).plusSites) :
    unitNorm ((U₃).extend 1).toConfig B ((Dₙ).spacingAt y) y ≤ r ((Dₙ).toDomSeq.sc y) := by
  have hy' := h𝒳.sc_le_of_Ω_subset hL (D := Dₙ) (fun _ ↦ subset_rfl) y
  refine hB.unitNorm_le hy' fun μ κ ↦ ?_
  obtain ⟨z, hz, hyz⟩ := mem_siteNbhd.1 (mem_inter.1 hy).2
  have hside := 𝔫.toBoundaryParams.twelve_mul_le_pi_side hL ℓ.ord_le
  have := pow_pos C.L_pos 𝔫.toBoundaryParams.eMc
  have := Nat.mul_le_mul_right (C.L ^ n) (show 12 ≤ 12 * C.L ^ 𝔫.toBoundaryParams.eMc by omega)
  have := pow_pos C.L_pos n
  have hnear (w) (hw : dinf w y ≤ 2) : w ∈ (𝔖₃).X :=
    (C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _ (mem_siteNbhd.2
      ⟨z, hz, (dinf_triangle w y z).trans (by omega)⟩)
  exact plaqCorners_subset_iff.2 ⟨(𝔖₃).plusSites_subset_X hy,
    hnear _ ((dinf_add_unit y μ).trans (by decide)),
    hnear _ ((dinf_add_unit y κ).trans (by decide)),
    hnear _ ((dinf_triangle _ (y + unit _ μ) y).trans
      (Nat.add_le_add (dinf_add_unit _ κ) (dinf_add_unit y μ)))⟩

/-- Core `prop:membership-moves`, the bound on `n'_{𝔄}` from `eq:factor-field` and
`eq:move-condition`. This applies directly to `IsConstructionPair.exists_isFactorField`. -/
theorem moveSource_le_of_isFactorField {r : ℕ → ℝ} {σ ν₁ : ℝ} (h : HasMoveProfile C n ν.rate r)
    (hσ : 0 ≤ σ) (hmove : 96 * (C.L : ℝ) ^ 4 * σ ≤ ν₁)
    {ι : Type*} {A : ι → Form1 N C.size} {l : List ι} {B : Form1 N C.size}
    (hB : IsFactorField G ((U₃).extend 1).toConfig (𝔖₃).X A l n
      (fun i ↦ σ * (1 / 2) ^ (n - i) * r i) B) (x : Site C.size) :
    h𝒳.moveSource hL 𝔫 ν Y₃ Z B x ≤ ν₁ / 24 * (Dₙ).layerProfile n r x := by
  have hL' : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hbig := mul_le_mul_of_nonneg_right (one_le_pow₀ hL' (n := 4)) hσ
  have hx := h.nonneg ((Dₙ).toDomSeq.sc x)
  refine le_trans (decaySup_le_layerProfile (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫)
    (Y₃ := Y₃) (ν := ν) h hσ ?_ x) (mul_le_mul_of_nonneg_right
      (by linarith) (by unfold DomainSeq.layerProfile; positivity))
  intro y hy
  rw [DomainSeq.layerProfile, ← mul_assoc, ← one_div]
  exact hB.unitNorm_le_of_mem_plusSites hy

/-- **The factor field of Core `prop:membership-moves`** on the enlarged domain of the first link,
from the bounds `a_{g_l}‖𝐀_l‖_∞ ≤ ρ_{2,g_l}` of its factors. -/
theorem isFactorField_of_factors [NeZero N] {ρ : EvaluationRadii} {β₀ c : ℝ}
    (hρ : ρ.IsValidForFactorField β₀ c C.k)
    {ι : Type*} {A : ι → Form1 N C.size} {l : List ι} {g : ι → ℕ}
    (hg : ∀ j ∈ l, g j ∈ Set.Icc n C.k) (hm : ∀ i, (l.map g).count i ≤ 2)
    (hA : ∀ j ∈ l, IsFieldOfSize C.toScales ((U₃).extend 1).toConfig (𝔖₃).X
      (g j) (ρ.ρ₂ (g j)) (A j))
    (hC : ∀ j ∈ l, ∀ b ∈ bondsIn (𝔖₃).X, A j b.1 b.2 ∈ G.lieC) :
    IsFactorField G ((U₃).extend 1).toConfig (𝔖₃).X A l n
      (fun i ↦ factorFieldConst C.L β₀ * c * (1 / 2) ^ (n - i) * ρ.ρ₀ i)
      (factorField (C.spacing 0) A l) :=
  isFactorField_factorField (S := C.toScales) (ρ := ρ.ρ₀) (g := g)
    𝔫.cubeTest.hG (U := ((U₃).extend 1).toConfig) (fun _ _ ↦ Subtype.prop _)
    hρ.β₀_nonneg hρ.c_pos.le hρ.c_le (fun j hj ↦ (hg j hj).1) hm
    (fun j hj ↦ ⟨(ρ.ρ₀_pos _).le, hρ.ρ₀_le_one _ (hg j hj).2⟩)
    (fun i _ ↦ (ρ.ρ₀_pos i).le) (fun i _ j hj hij ↦ hρ.growth i _ hij (hg j hj).2)
    (fun j hj ↦ hρ.ρ₂_eq _ (hg j hj).2 ▸ hA j hj) hC

/-- **The move source in Core `prop:membership-moves`**, at every site, for a product
in any order with at most two factors at each scale. The empty list gives the zero move.
Only the two bounds of `IsFieldOfSize` enter, including for the free field. -/
theorem moveSource_le_of_factors [NeZero N] {ρ : EvaluationRadii} {β₀ c ν₁ : ℝ}
    (hρ : ρ.IsValidForFactorField β₀ c C.k) (h : HasMoveProfile C n ν.rate ρ.ρ₀)
    (hmove : 96 * (C.L : ℝ) ^ 4 * factorFieldConst C.L β₀ * c ≤ ν₁)
    {ι : Type*} {A : ι → Form1 N C.size} {l : List ι} {g : ι → ℕ}
    (hg : ∀ j ∈ l, g j ∈ Set.Icc n C.k) (hm : ∀ i, (l.map g).count i ≤ 2)
    (hA : ∀ j ∈ l, IsFieldOfSize C.toScales ((U₃).extend 1).toConfig (𝔖₃).X
      (g j) (ρ.ρ₂ (g j)) (A j))
    (hC : ∀ j ∈ l, ∀ b ∈ bondsIn (𝔖₃).X, A j b.1 b.2 ∈ G.lieC) (x : Site C.size) :
    h𝒳.moveSource hL 𝔫 ν Y₃ Z (factorField (C.spacing 0) A l) x ≤
      ν₁ / 24 * (Dₙ).layerProfile n ρ.ρ₀ x := by
  have hB := isFactorField_of_factors (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (Y₃ := Y₃) (Z := Z)
    hρ hg hm hA hC
  rw [mul_assoc _ (factorFieldConst ..)] at hmove
  refine moveSource_le_of_isFactorField h ?_ hmove hB x
  have := hρ.β₀_nonneg
  exact mul_nonneg (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)) hρ.c_pos.le

end Label.AreSmallOld

end CoreLean.WilsonLoop
