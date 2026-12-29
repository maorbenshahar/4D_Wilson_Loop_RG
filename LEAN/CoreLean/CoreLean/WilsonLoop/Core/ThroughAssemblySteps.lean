module

public import CoreLean.WilsonLoop.Core.ThroughAssemblyFactors
public import CoreLean.WilsonLoop.Core.MembershipThroughFieldsFrame

/-!
# Root, reset and change of gauge in the product of a frame

## Main statements

* `Test.root` supplies both choices of units from the root layers.
* `ThirdPassage.step` and `exists_reset` give the local conclusions at a level
  of the second kind strictly before the operation producing the frame.

## References

Core `prop:membership-through`, `cor:through-layers`, `eq:through-product`,
`eq:third-base-reset`, `eq:nested-units`, `def:chain-base`(iii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticeKappa SmallFieldBlocks Transports

variable {N R : ℕ} {G : GaugeGroup N} {C : CubeSystem} {𝔟 : BoundaryParams C G}
  {T : ThroughFormation} {D : T.Geometry 𝔟 R} {i s r : Fin (R + 1)} {ν : FlowNumbers}
  {x : Site C.size} {a b : ℝ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace ThroughFormation.Geometry

/-- The first or third condition of Core `eq:base` on a later level. -/
def Test (D : T.Geometry 𝔟 R) (r : Fin (R + 1)) (x : Site C.size) (a b : ℝ) : Prop :=
  (x ∈ (D.level r).Y ∧ a = D.units r x ∧ b = C.spacing 0 / 2) ∨
    ∃ 𝔖, (D.level r).IsSetting D.large 𝔖 ∧ x ∈ 𝔖.Y ∧
      a = 𝔖.D.spacingAt x ∧ b = 𝔖.D'.spacingAt x

/-- Units and all first-bound sites of a test (`eq:nested-units`). -/
theorem Test.bounds (h : D.Test r x a b) :
    C.spacing 0 ≤ a ∧ a ≤ D.units r x ∧ 0 < b ∧ b ≤ a ∧
    ∀ z, C.spacing 0 * d1 x z ≤ b → z ∈ (D.level r).Y := by
  have h₀ := C.spacing_pos 0
  rcases h with ⟨hx, rfl, rfl⟩ | ⟨S, hS, hx, rfl, rfl⟩
  · have h : C.spacing 0 ≤ D.units r x := C.spacing_monotone (Nat.zero_le _)
    refine ⟨h, le_rfl, by positivity, by linarith, fun z hz ↦ ?_⟩
    have hz' : d1 x z = 0 := by
      by_contra! he
      have : (1 : ℝ) ≤ d1 x z := by exact_mod_cast Nat.one_le_iff_ne_zero.2 he
      nlinarith
    rwa [← eq_of_d1_eq_zero hz']
  · obtain ⟨hy, ha⟩ := setting_subset_and_unit_le hS
    refine ⟨C.spacing_monotone (Nat.zero_le _), ha _, S.D'.spacingAt_pos _, S.spacingAt_le _,
      fun z hz ↦ hy (S.mem_X_of_d1_le hx ?_)⟩
    have hd := (div_le_one (S.D.spacingAt_pos x)).2 (hz.trans (S.spacingAt_le x))
    rw [spacing_mul_div_spacingAt] at hd
    have hL : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
    exact_mod_cast (div_le_one (by positivity)).1 hd

/-- The centre lies in the domain of the later operation. -/
theorem Test.mem (h : D.Test r x a b) : x ∈ (D.level r).Y :=
  h.bounds.2.2.2.2 x (by simpa [d1_self] using h.bounds.2.2.1.le)

local notation "Source" =>
  Label.AreSmallOld.thirdSetting (Level.smallOld (D.level i)) 𝔟 D.large (Level.Y₁ (D.level i))

/-- The finer ball and its spacing at an earlier link, Core `eq:nested-units`. -/
theorem Test.source (h : D.Test r x a b) (hi : i < r) (ho : T.n r ≤ T.n i)
    (hn : ¬ D.ResetsAt i x) (h₆ : 6 ≤ C.L ^ 𝔟.eMc) :
    b ≤ (Source).D'.spacingAt x ∧ ∀ z, C.spacing 0 * d1 x z ≤ b → z ∈ (Source).Y := by
  obtain ⟨-, ha, -, hb, hy⟩ := h.bounds
  have hx := h.mem
  constructor
  · rcases h with ⟨-, -, rfl⟩ | ⟨S, hS, hx', -, -⟩
    · exact (half_le_self (C.spacing_pos _).le).trans (C.spacing_monotone (Nat.zero_le _))
    refine (hb.trans ha).trans (spacingAt_third hi ho ?_ hn)
    rcases hS with rfl | rfl | rfl
    · exact hx'
    · exact (D.level r).collars.subset₂₃ (mem_sdiff.1 hx').1
    · exact (D.level r).collars.subset₂₃ ((D.level r).collars.subset₁₂ (mem_sdiff.1 hx').1)
  · intro z hz
    by_cases ht : T.second i
    · exact mem_sdiff.2 ⟨D.Y_subset_Y₁ hi (hy z hz), fun h' ↦
        notMem_after_reset hi hx (hb.trans ha) (.inr ⟨h₆, rfl, fun h ↦ hn ⟨ht, h⟩⟩)
          z hz z (by simp) (subset_siteNbhd _ _ h')⟩
    · exact subset_thirdSetting_of_first hi ht (hy z hz)

variable [NeZero N] [CompactSpace G.carrier] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {A Aℝ : Set E} {O : ∀ j, D.Operation E j} {p : E} {g : ∀ j, (D.level j).Grids}

/-- Both root bounds of Core `cor:through-layers` give the initial factor. -/
theorem Test.root {P : PairSpaceParams N C G} {ρ : EvaluationRadii} {KΛ : ℝ}
    (h : D.Test r x a b) (hp : p ∈ A)
    (H : D.ThroughLayers (g 0) ν A Aℝ (O 0).U (O 0).F KΛ P ρ (fun j ↦ (O j).background)) :
    IsLinkFactorAt C.toScales (O 0).U.toConfig ((O 0).F p) a b ((1 + ν.βd) / 2) x
      ((C.L : ℝ) ^ 2 * T.τ₀ r) := by
  obtain ⟨ha, ha', hb, hb', hy⟩ := h.bounds
  refine H.root_linkFactor hp ((C.spacing_pos 0).trans_le ha) ha' hb hb' hy ?_
  rcases h with ⟨hx, rfl, rfl⟩ | ⟨S, hS, hx, rfl, rfl⟩
  · have hf := H.field r p hp x hx
    exact (isTwoUnitBoundAt_of_unitNorm_le hf ((unitNorm_nonneg
      ((C.spacing_pos 0).le.trans ha)).trans hf) hb.le
        (half_lt_self (C.spacing_pos 0))).gradIncrement_le
  · exact H.holder r p hp S hS x hx

/-- Data of the third pair and the axial change in Core `prop:membership-through`.
The parameter-independent fields and the incoming logarithm are those of the
operation. The gain is read separately on every later domain. -/
structure ThirdPassage (g : (D.level i).Grids) (ν : FlowNumbers) (A Aℝ : Set E)
    (O : ∀ j, D.Operation E j) (s : Fin (R + 1)) where
  op : ROperationParams
  operation : op.toOperationParams = T.P i
  W : Finset (Site C.size)
  β' : ℝ
  t : ℝ
  e : ℝ
  α₀ : ℝ
  q : ℝ
  ε : ℝ
  Z : MinimiserCentre G C.toScales
  h₀ : Site C.size → G.carrier
  Z₃ : ThirdPairData N C.toScales
  c : E → Config N C.size
  k : E → Site C.size → GLN
  w : E → Site C.size → GLN
  family : (D.level i).term.IsThirdPairFamily op (D.level i).components g.first 𝔟 W
    ((1 + ν.βd) / 2) β' t e (T.eb i) α₀ q ν.a₀v ε (O i).background Z h₀ Z₃ A Aℝ c k w
    (O i).frame
  base : Z₃.base = (O i).U.toConfig
  gauge : (O i).third.toConfig = Z₃.gaugeField
  u : Site C.size → G.carrier
  next : (O s).U = (O i).third.gauge u
  form : (O s).F = fun p ↦ AdF1 (fun x ↦ (u x : GLN))
    ((Z₃.withThird (c p) (k p) (w p)).baseForm (D.level i).Y₁ (D.level s).outer ((O i).frame p))
  gain : ∀ j : Fin (R + 1), i < j → T.w i j = (D.level i).term.unitGainOn op
    (D.level i).components g.first (D.level j).Y (D.units j)

variable {gs : (D.level i).Grids} {j : Fin (R + 1)}

omit [NeZero N] [CompactSpace G.carrier] in
private theorem reads (hi : i < s) (hs : s < r) (h : D.Test r x a b)
    (z) (hz : C.spacing 0 * d1 x z ≤ b) (y) (hy : dinf z y ≤ 2) :
    y ∈ (D.level i).Y₁ := by
  have hx := (D.level s).X_subset_Y₃ (D.Y_subset_X hs h.mem)
  apply D.mem_Y₁_of_dinf_le_unit_add_two hi hx
  have hd : (dinf x y : ℝ) ≤ d1 x z + 2 := by
    exact_mod_cast (dinf_triangle x z y).trans (Nat.add_le_add (dinf_le_d1 _ _) hy)
  have hb : b ≤ D.units s x := h.bounds.2.2.2.1.trans (h.bounds.2.1.trans
    ((D.spacingAt_le hs h.mem).trans (C.spacing_monotone ((D.level s).o_le_m D.large x))))
  linarith [mul_le_mul_of_nonneg_left hd (C.spacing_pos 0).le]

private theorem ThirdPassage.agree (Z : ThirdPassage gs ν A Aℝ O j)
    (hi : i < s) (hs : s < r) (h : D.Test r x a b)
    (z) (hz : C.spacing 0 * d1 x z ≤ b) (μ) (y) (hy : dinf z y ≤ 1) :
    AdF1 (fun x ↦ (Z.u x : GLN)) (Z.Z₃.withThird (Z.c p) (Z.k p) (Z.w p)).form μ y =
      (O j).F p μ y := by
  rw [Z.form]
  have hm := reads hi hs h z hz
  exact congrArg (Ad (Z.u y : GLN)) (ThirdPairData.baseForm_eqOnBondsIn
    (Z.Z₃.withThird (Z.c p) (Z.k p) (Z.w p)) (D.level i).Y₁ (D.level j).outer ((O i).frame p)
    (μ, y) (mem_bondsIn.2 ⟨hm y (by omega), hm _ ((dinf_triangle z y _).trans
      ((Nat.add_le_add_left (dinf_self_add_unit y μ) _).trans (by omega)))⟩)).symm

/-- Core `eq:through-product` outside the reset region. The small logarithm
is the one in `prop:third-pair-base` on the bonds outside the hole. -/
theorem ThirdPassage.step (Z : ThirdPassage gs ν A Aℝ O j)
    (hi : i < s) (hs : s < r) (ht : T.second i) (hn : ¬ D.ResetsAt i x)
    (h : D.Test r x a b) (hp : p ∈ A) {J : Form1 N C.size}
    (hf : (O i).frame p = movedForm (C.spacing 0) J ((O i).F p)) :
    LocalLinkStep C.toScales G b x (O i).U.toConfig (O j).U.toConfig
      ((O i).F p) J ((O j).F p) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hO, hW⟩ := Z.family.exists_isThirdPairOperation p hp
  have hu (z) : (Z.u z : GLN) ∈ G.carrier := (Z.u z).property
  have hA := Z.family.frameForm_mem p hp
  rw [hf] at hW hA
  have ht' := hO.localLinkStep (F := (O i).F p) (J := J) hu (hO.isThirdPairData.hole_eq ▸ hW)
    (hO.isThirdPairData.hole_eq ▸ fun c hc ↦ (hA c hc).2) (b := b) (x := x)
  have h₆ : 6 ≤ C.L ^ 𝔟.eMc := le_trans (by decide) hO.fourteen_le
  obtain ⟨v, hv, hv'⟩ := ht' (by
    rw [hO.isThirdPairData.hole_eq, gs.first_eq, Z.operation]
    intro z hz y hy
    exact mem_sdiff.2 ⟨reads hi hs h z hz y hy, notMem_after_reset (hi.trans hs) h.mem
      (h.bounds.2.2.2.1.trans h.bounds.2.1) (.inr ⟨h₆, rfl, fun h ↦ hn ⟨ht, h⟩⟩) z hz y hy⟩)
  refine ⟨v, hv, fun z hz μ ↦ ?_⟩
  obtain ⟨he, he', he''⟩ := hv' z hz μ
  refine ⟨?_, he'.trans (Z.agree hi hs h z hz μ z (by simp)),
    fun m ↦ (he'' m).trans (Z.agree hi hs h z hz μ _ (dinf_self_add_unit z m))⟩
  rw [Z.next, GField.toConfig_gauge, Z.gauge, ← Z.base]
  exact he

/-- The uniform reset estimate for Core `eq:through-product`. The coefficient
`B` compares the error of the third pair with the error of the level. -/
def ResetBound (N : ℕ) [NeZero N] (B K δ : ℝ) : Prop :=
  ∀ {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {𝔟 : BoundaryParams C G}
    {T : ThroughFormation} {R : ℕ} {D : T.Geometry 𝔟 R} {ν : FlowNumbers}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A Aℝ : Set E} {O : ∀ j, D.Operation E j} {p : E} {i j s r : Fin (R + 1)}
    {gs : (D.level i).Grids} {x : Site C.size} {a b : ℝ}
    (Z : ThirdPassage gs ν A Aℝ O j), Z.e ≤ δ → Z.e ≤ B * T.e i →
    i < s → s < r → D.ResetsAt i x → D.Test r x a b → p ∈ A →
    IsLinkFactorAt C.toScales (O j).U.toConfig ((O j).F p) a b ((1 + ν.βd) / 2) x
      ((C.L : ℝ) ^ 2 * (K * (T.e i * T.w i r)))

/-- Core `eq:third-base-reset` supplies the reset numbers independently of
the length of the formation, its domains and its parameters. -/
theorem exists_reset (N : ℕ) [NeZero N] (B : ℝ) (hB : 0 < B) :
    ∃ K > 0, ∃ δ > 0, ResetBound N B K δ := by
  obtain ⟨K, hK, δ, hδ, H⟩ := Label.IsThirdPairOperation.exists_reset_linkFactor N
  refine ⟨K * B, mul_pos hK hB, δ, hδ, ?_⟩
  intro G _ C 𝔟 T R D ν E _ _ A Aℝ O p i j s r gs x a b Z he he' hi hs hn h hp
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hO, -⟩ := Z.family.exists_isThirdPairOperation p hp
  obtain ⟨-, ha, hb, hba, hy⟩ := h.bounds
  have hir := hi.trans hs
  have hu (z) : (Z.u z : (Matrix (Fin N) (Fin N) ℂ)ˣ) ∈ G.carrier :=
    (Z.u z).property
  have hX := D.Y_subset_Y₁ hir
  rw [← gs.first_eq] at hX
  have hF (z) (hz : z ∈ (D.level r).Y) :
      D.units r z ≤ (hO.areSmallOld.chainOldSeq D.large).spacingAt z := by
    apply C.spacing_monotone
    exact (D.m_le_o hir hz).trans ((Blocks.DomSeq.mem_iff _ _ _).1
      ((DomainSeq.mem_toDomSeq_Ω _).2 (hO.areSmallOld.Ω_subset_chainOldΩ _
        ((D.level i).term.toDomainSeq.toDomSeq.mem_sc z))))
  have hreset := H hO D.large he (u := fun z ↦ ↑(Z.u z)) hu
    (F := (D.level r).smallOld.chainNewSeq D.large)
    hX hF (by rw [Z.operation]; exact hn.2) hy hb hba ha
  rw [Z.next, GField.toConfig_gauge, Z.gauge, Z.gain r hir]
  have hw : 0 ≤ (D.level i).term.unitGainOn Z.op (D.level i).components gs.first
      (D.level r).Y (D.units r) := Label.unitGainOn_nonneg fun z _ ↦ (C.spacing_pos _).le
  have hf := hreset.mono hb.le (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he' hw) hK.le) (sq_nonneg _))
  rw [mul_assoc B, ← mul_assoc K] at hf
  refine ⟨hf.toIsTwoUnitBoundAt.congr hb.le (fun z hz μ ↦
    ⟨rfl, Z.agree (p := p) hi hs h z hz μ z (by simp),
      fun m ↦ Z.agree (p := p) hi hs h z hz μ _ (dinf_self_add_unit z m)⟩), fun z hz ↦ ?_⟩
  rw [← unitNorm_congr_form (fun μ y h' ↦ Z.agree (p := p) hi hs h z hz μ y h')]
  exact hf.near z hz

end ThroughFormation.Geometry

end CoreLean.WilsonLoop
