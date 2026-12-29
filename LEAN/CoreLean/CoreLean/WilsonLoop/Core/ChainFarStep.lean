module

public import CoreLean.WilsonLoop.Core.ChainFarLink
public import CoreLean.WilsonLoop.Core.ChainSourceFar
public import CoreLean.WilsonLoop.Core.SequenceSpacingDistance

/-!
# A step of the comparison with the plain chain

In Core `lem:chain-far`, the fields of `lem:kept-anchors` are measured in a setting
which need not be the sequence forming the outer averages (in particular at link 2).
We compare the units only on the blocks used by an average. The moved representatives
of the preceding configurations need agree with the data only at the bond in question.

## Main statements

* `move_decay` transports the unit bound from `lem:kept-anchors`(i).
* `Previous.of_linkError` and `Previous.initial` supply the two kinds of input.
* `StepCharts.isStep` gives the step for the actual logarithms of the data.

## References

Core `lem:chain-far`, “The differences of the data” and “The recursion”.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ChainFar

open Transports SequenceIndex DomainSeq SmallFieldBlocks AverageHolo

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e e' d d' k R R' T T' M : ℕ}
  {he : e ≤ S.mT} {he' : e' ≤ S.mT} {hd : d ≤ S.mT} {hd' : d' ≤ S.mT} {hk : k ≤ S.mT}
  {𝔖 : LocalisedSetting he R he' R'} {D : DomainSeq S d hd T} {D' : DomainSeq S d' hd' T'}
  {D₀ : DomainSeq S k hk M} {V Z Y : Finset (Site S.size)} {Q : Numbers}
  {U : Config N S.size} {F A P : Form1 N S.size} {β : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The factor 16 for the transported field in `lem:chain-far`. The differences
are taken at the transformed base, so no derivative of the frame is needed. -/
theorem move_decay [NeZero M] (hf : 𝔖.UnitDecaysFrom D₀ V Z β (Q.δ₅ / 2) Q.KH U F)
    {x : Site S.size} (hx : x ∈ V) {g : Site S.size → GLN}
    (hg : ∀ B : Mat, ‖Ad (g x) B‖ ≤ 16 * ‖B‖)
    {t : ℝ} (ht : (Source.ofSeq D₀ ↑Z).Far x t) :
    unitNorm (U.gauge g) (AdF1 g F) (𝔖.D.spacingAt x) x ≤
      16 * Q.KH * Real.exp (-(Q.δ₅ / 2) * t) := by
  have hn {ι : Type} [Fintype ι] (f : ι → Mat) : ‖fun i ↦ Ad (g x) (f i)‖ ≤ 16 * ‖f‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
      (hg _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm f i) (by norm_num))
  have ha := (𝔖.D.spacingAt_pos x).le
  rw [mul_assoc, neg_mul]
  refine le_trans (b := 16 * unitNorm U F (𝔖.D.spacingAt x) x) ?_
    (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right LocalisedSetting.unitHolder_nonneg).trans
      (hf x hx t ht)) (by norm_num))
  simp only [unitNorm, gradU_gauge, AdF1, mul_add, mul_left_comm 16 (𝔖.D.spacingAt x),
    mul_left_comm 16 (𝔖.D.spacingAt x ^ 2)]
  exact add_le_add (mul_le_mul_of_nonneg_left (hn _) ha)
    (mul_le_mul_of_nonneg_left (hn _) (sq_nonneg _))

/-- The previous field and change of gauge on the blocks of an outer bond.
The number `l ≥ 1` allows a change of units between the two sequences. -/
structure Previous (D : DomainSeq S d hd T) (Y : Finset (Site S.size)) (l : ℝ)
    (A P : Form1 N S.size) (w v : Site S.size → GLN) (prev : Site S.size → ℝ) : Prop where
  field : ∀ b ∈ bondsIn Y, D.spacingAt b.2 * ‖(A - P) b.1 b.2‖ ≤ l * prev b.2
  gauge : ∀ x ∈ Y, ‖((w x * (v x)⁻¹ : GLN) : Mat) - 1‖ ≤ l * prev x

/-- The two configurations before link 3 are the same, Core `def:plain-chain`. -/
theorem Previous.initial (D : DomainSeq S d hd T) (Y : Finset (Site S.size)) (l : ℝ)
    (A : Form1 N S.size) (w : Site S.size → GLN) : Previous D Y l A A w w 0 := by
  constructor <;> intros <;> simp

/-- Both contributions on the blocks of a later outer average are bounded by
the preceding joint error from `eq:link-difference` and `eq:gauged-difference`. -/
theorem Previous.of_linkError [NeZero T'] {l : ℝ} (hl : 1 ≤ l)
    (ha : ∀ x ∈ Y, D.spacingAt x ≤ l * D'.spacingAt x) :
    Previous D Y l A P (D'.moveGauge A U) (D'.moveGauge P U) (D'.linkError U A P) := by
  constructor
  · intro b hb
    refine (mul_le_mul_of_nonneg_right (ha _ (mem_bondsIn.1 hb).1) (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_norm_le_unitNorm (D'.spacingAt_pos _).le _).trans
      (le_add_of_nonneg_right (norm_nonneg _))) (by linarith)
  · intro x _
    exact (le_add_of_nonneg_left (unitNorm_nonneg (D'.spacingAt_pos x).le)).trans
      (le_mul_of_one_le_left (add_nonneg (unitNorm_nonneg (D'.spacingAt_pos x).le)
        (norm_nonneg _)) hl)


variable [NeZero T] {r l : ℝ} {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)}
  {B Bp B₀ : ComplexData N S} {prev : Site S.size → ℝ}

/-- Local representatives for an outer average in `lem:chain-far`. The equalities
are at one bond only. In particular the two configurations need not be in the
common gauge in the boxes. -/
structure OuterModels (D : DomainSeq S d hd T) (G : GaugeGroup N) (r l : ℝ)
    (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)) (Y : Finset (Site S.size))
    (B Bp : ComplexData N S) (H : Form1 N S.size) (prev : Site S.size → ℝ) where
  base : GField G S.size
  A : Form1 N S.size
  P : Form1 N S.size
  w : Site S.size → GLN
  v : Site S.size → GLN
  patch : D.OuterPatch hi b Y base r
  smallA : D.InBlockDisc G Y r A
  smallP : D.InBlockDisc G Y (r / 2) P
  smallH : D.InBlockDisc G Y r H
  smallw : ∀ x ∈ Y, ‖(w x : Mat) - 1‖ ≤ 1 / 4
  smallv : ∀ x ∈ Y, ‖(v x : Mat) - 1‖ ≤ 1 / 4
  before : Previous D Y l A P w v prev
  actual : B i b.1 b.2 = D.linkData 1 (AdF1 w H)
    ((moveC base.toConfig ((S.spacing 0 : ℂ) • A)).gauge w) i b.1 b.2
  plain : Bp i b.1 b.2 = D.linkData 1 0
    ((moveC base.toConfig ((S.spacing 0 : ℂ) • P)).gauge v) i b.1 b.2

variable [NeZero N]

/-- The three terms of the supremum in the outer data estimate of `lem:chain-far`
from one upper bound on the sum over the determining blocks. -/
theorem OuterModels.rows_le (m : OuterModels D G r l hi b Y B Bp F prev)
    (hG : G.LieInput) (hr : 0 < r) (hc : HasOuterAverageChart G S.L r)
    (hm : 2 ≤ S.mT) (hb : b ∉ D.layerBonds i hi)
    (h₀ : ‖((B₀ i b.1 b.2)⁻¹ : GLN).val‖ ≤ 1)
    (h₁ : ‖((B i b.1 b.2 * (B₀ i b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ ≤ 1 / 2)
    (h₂ : ‖((Bp i b.1 b.2 * (B₀ i b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ ≤ 1 / 2)
    (hl : 1 ≤ l) (ha : ∀ x ∈ Y, D.spacingAt x ≤ l * 𝔖.D.spacingAt x)
    {t : ℝ} (ht : 0 ≤ t)
    (hs : ∀ x ∈ Y, unitNorm U F (𝔖.D.spacingAt x) x + prev x ≤ t) :
    ‖B.bondRows B₀ i b - Bp.bondRows B₀ i b‖ ≤ outerDataConst r * l * t := by
  have hl₀ : 0 ≤ l := zero_le_one.trans hl
  have hp (x) (hx : x ∈ Y) : prev x ≤ t :=
    (le_add_of_nonneg_left (unitNorm_nonneg (𝔖.D.spacingAt_pos x).le)).trans (hs x hx)
  have hp₀ (x) (hx : x ∈ Y) : 0 ≤ prev x :=
    nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (m.before.gauge x hx)) (by linarith)
  rw [ComplexData.bondRows, ComplexData.bondRows, bondRows_congr m.actual rfl,
    bondRows_congr m.plain rfl, mul_assoc]
  rw [m.actual] at h₁
  rw [m.plain] at h₂
  refine hc.norm_bondRows_sub_le hG hr hm m.patch hb m.smallA m.smallP m.smallH
    m.smallw m.smallv rfl rfl h₀ h₁ h₂ (mul_nonneg hl₀ ht) ?_ ?_ ?_
  · exact fun c h ↦ (m.before.field c h).trans
      (mul_le_mul_of_nonneg_left (hp _ (mem_bondsIn.1 h).1) hl₀)
  · intro c h
    have hx := (mem_bondsIn.1 h).1
    refine (mul_le_mul_of_nonneg_right (ha _ hx) (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_norm_le_unitNorm (𝔖.D.spacingAt_pos _).le _).trans
      ((le_add_of_nonneg_right (hp₀ _ hx)).trans (hs _ hx))) hl₀
  · exact fun x h ↦ (m.before.gauge x h).trans (mul_le_mul_of_nonneg_left (hp x h) hl₀)


variable [NeZero T'] [NeZero M] {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- The difference of the logarithms at the common regular datum in `lem:chain-far`. -/
def rowDifference (D' : DomainSeq S d' hd' T') (B Bp B₀ : ComplexData N S) :
    LBond D'.toSeqDom → Mat :=
  WilsonLoop.layerRows (B.toLayer D') (B₀.toLayer D') -
    WilsonLoop.layerRows (Bp.toLayer D') (B₀.toLayer D')

/-- Data for applying the outer average and moved minimiser estimates to a link
of `lem:chain-far`. `raw` and `rawp` are the prescriptions of `def:chain-pair`
and `def:plain-chain`. `B` and `Bp` allow for the box transformation, which
does not change a bond beginning outside the treated set. -/
structure StepCharts (Q : Numbers) (G : GaugeGroup N) (D₀ : DomainSeq S k hk M)
    (Z : Finset (Site S.size)) (D : DomainSeq S d hd T) (D' : DomainSeq S d' hd' T')
    (𝔖 : LocalisedSetting he R he' R') (V : Finset (Site S.size))
    (F : Form1 N S.size) (g : Site S.size → GLN) (raw rawp B Bp B₀ : ComplexData N S)
    (prev : Site S.size → ℝ) (r l : ℝ) : Prop where
  actual : ∀ c, D'.lbondCentre c ∉ Z → B.toLayer D' c = raw.toLayer D' c
  plain : ∀ c, D'.lbondCentre c ∉ Z → Bp.toLayer D' c = rawp.toLayer D' c
  small : ‖WilsonLoop.layerRows (B.toLayer D') (B₀.toLayer D')‖ ≤ Q.radius
  smallp : ‖WilsonLoop.layerRows (Bp.toLayer D') (B₀.toLayer D')‖ ≤ Q.radius
  outer : ∀ c, D'.lbondCentre c ∉ Z →
    (c.1.2.2, D'.lbondSite c) ∉ D.layerBonds c.scale c.2.1 →
    ‖((B₀.toLayer D' c)⁻¹ : GLN).val‖ ≤ 1 ∧
    ‖((B.toLayer D' c * (B₀.toLayer D' c)⁻¹ : GLN) : Mat) - 1‖ ≤ 1 / 2 ∧
    ‖((Bp.toLayer D' c * (B₀.toLayer D' c)⁻¹ : GLN) : Mat) - 1‖ ≤ 1 / 2 ∧
    ∃ Y : Finset (Site S.size), Y ⊆ V ∧
      (∀ x ∈ Y, D₀.siteDist (D'.lbondCentre c) x ≤ Q.width) ∧
      (∀ x ∈ Y, D.spacingAt x ≤ l * 𝔖.D.spacingAt x) ∧
      (∀ x ∈ Y, ∀ E : Mat, ‖Ad (g x) E‖ ≤ 16 * ‖E‖) ∧
      Nonempty (OuterModels D G r l c.2.1 (c.1.2.2, D'.lbondSite c) Y B Bp (AdF1 g F) prev)

variable {I Ip : ComplexData N S} {H : Form1 N S.size} {W Wp : Config N S.size}
  {curr : Site S.size → ℝ}

/-- **The differences of the data and the recursion** of `lem:chain-far`. The
inner support, the decay of the chain field and the moved minimiser response
are separate inputs. The common distance is that of the new sequence. -/
theorem StepCharts.isStep
    (m : StepCharts Q G D₀ Z D D' 𝔖 V F g (D.linkData I H W)
      (D.linkData Ip 0 Wp) B Bp B₀ prev r l)
    (hG : G.LieInput) (hr : 0 < r) (hc : HasOuterAverageChart G S.L r)
    (hl : 1 ≤ l) (hav : outerDataConst r * l ≤ Q.Cav) (hm : 2 ≤ S.mT)
    (hD : ∀ j, D'.Ω j ⊆ D₀.Ω j) (hL : S.L ≤ T' * S.L ^ d')
    (hsep : summationR1 S.L (1 / 2) (Q.rate / 8) ≤ ((T' * S.L ^ d' : ℕ) : ℝ))
    (hi : ∀ i (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)),
      (S.cells i hi).centre b.2 ∉ Z → I i b.1 b.2 = Ip i b.1 b.2)
    (hf : 𝔖.UnitDecaysFrom D₀ V Z β (Q.δ₅ / 2) Q.KH U F)
    (he : ∀ x, curr x ≤ Q.response * D'.linkMoment Q.δ₂ (rowDifference D' B Bp B₀) x) :
    IsStep Q (Source.ofSeq D₀ ↑Z) D' (rowDifference D' B Bp B₀) prev curr
      (fun x ↦ unitNorm (U.gauge g) (AdF1 g F) (𝔖.D.spacingAt x) x) := by
  refine ⟨siteDist_le_of_Ω_subset hD, hL, hsep, ?_, he⟩
  intro c
  by_cases hz : D'.lbondCentre c ∈ Z
  · refine .inr (.inl ⟨hz, ?_⟩)
    rw [two_mul, rowDifference, Pi.sub_apply]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_le_pi_norm _ c).trans m.small)
      ((norm_le_pi_norm _ c).trans m.smallp))
  by_cases hb : (c.1.2.2, D'.lbondSite c) ∈ D.layerBonds c.scale c.2.1
  · left
    have heq := (m.actual c hz).trans ((linkData_of_mem c.2.1 hb).trans
      ((hi _ c.2.1 (c.1.2.2, D'.lbondSite c) hz).trans
        ((linkData_of_mem c.2.1 hb).symm.trans (m.plain c hz).symm)))
    simp only [rowDifference, Pi.sub_apply, WilsonLoop.layerRows, heq, sub_self]
  obtain ⟨h₀, h₁, h₂, Y, hY, hw, ha, hg, ⟨model⟩⟩ := m.outer c hz hb
  refine .inr (.inr ⟨↑Y, hw, fun x hx t _ ht ↦ move_decay hf (hY hx) (hg x hx) ht, ?_⟩)
  intro t ht hs
  exact (model.rows_le hG hr hc hm hb (B₀ := B₀) h₀ h₁ h₂ hl ha ht hs).trans
    (mul_le_mul_of_nonneg_right hav ht)

end CoreLean.WilsonLoop.ChainFar
