module

public import CoreLean.WilsonLoop.Core.TwoRunFields
public import CoreLean.WilsonLoop.Core.TensorDivergenceDomain
public import CoreLean.WilsonLoop.Core.DivergenceFormsGrid
import CoreLean.WilsonLoop.Core.SingleLayerHolder
import CoreLean.WilsonLoop.Core.TwistForms
import CoreLean.WilsonLoop.Core.TwoRunFirstRemainderLocal
import CoreLean.WilsonLoop.Core.TwoRunCubeLipschitz
import CoreLean.WilsonLoop.Core.TwoRunFieldA
import CoreLean.WilsonLoop.Core.TwoRunOperatorDefects

/-!
# Small tensor divergences near `Z(σ)` in the norms of a step of two runs

Supplement `lem:tensor-divergence`(i): a `1`-form which near `Z(σ)` is the divergence of a small
tensor in flat gauges, up to a small `1`-form, is there the `1`-form of a source in divergence form
which is small in the norm `‖·‖_{β,1}` on `Y(σ)`.

## Main definitions

* `TwoRunStep.IsTensorFormNear`: the tensor form of a `1`-form of run A near a site, in a gauge in
  which `Ũ` is near `1` (Supplement `eq:tensor-form`).

## Main statements

* `WalkLocal.retainedTripleSetSourceNorm_le_of_isOfSizeOn`: on a sequence with one layer, the norm
  `‖(K, ψ, p)‖_{β,1}` from the five numbers of Core `eq:local-divergence-size`.
* `WalkLocal.retainedTripleSetHolder_congr_of_support`: the Hölder norm of a form reads the
  configuration near the support of the form only.
* `exists_forms_of_tensorFrames_near`, `exists_source_of_tensorFrames`: the lemma on a
  sequence with one layer, near any set, for a gauge field and for a configuration which lies in `G`
  near the set only.
* `TwoRunStep.exists_source_of_isTensorFormNear` uses frames of radius `7a_n/4` for small `α`.
* `TwoRunStep.exists_source_of_isTensorFormNear_of_largeRadius` uses frames of radius `13a_n/4`
  for every step.

## Implementation notes

* The source asks for a frame on every cube `□̃⁹ ⊆ Y(σ)`.  Here frames are asked near `Z(σ)` only,
  on balls of radius `7a_n/4` or `13a_n/4`. The cells of the partition of unity have side `a_n`.
* The configuration `Ũ` has values in `G` near `Z(σ)` only, and the norms test arbitrary shortest
  paths.  The triple is built for the configuration which is `Ũ` where `Ũ` lies in `G` and `1`
  elsewhere.  Its forms vanish beyond `5a_n/2` from `Z(σ)`, so a path of length `≤ a_n` which
  starts or ends in their support runs where the two configurations agree.

## References

* Supplement `lem:tensor-divergence`(i), `eq:tensor-form`, `prop:two-run-gradients`.
* Core `eq:divergence-source-norm`, `eq:local-divergence-size`, `eq:holder`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex WilsonLoop

/-! ### The norms of a source on a sequence with one layer -/

namespace WalkLocal

open Transports LatticePaths

variable {N : ℕ} {S : SeqDom} {Y : Set (Tor (ellT S.L S.mT))} {n : ℕ} {β : ℝ}

/-- **The Hölder norm of a form reads the configuration near the support of the form** (Core
`eq:divergence-source-norm`): on a sequence with one layer `n`, two configurations which agree
within `a_n` of the sites where `f` does not vanish give the same norm. -/
theorem retainedTripleSetHolder_congr_of_support (hsc : ∀ x, S.toDomSeq.sc x = n) {ι : Type}
    {V V' : Config N (SequenceAverages.N0 S)} (w : Bp S → ℝ) (σ : ℝ)
    {f : ι → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
    (h : ∀ i x, f i x ≠ 0 → ∀ z, Blocks.dinf z x ≤ S.L ^ n → ∀ μ, V μ z = V' μ z) :
    retainedTripleSetHolder Y V w β σ f = retainedTripleSetHolder Y V' w β σ f := by
  have key {i x x' γ} (hγ : IsShortest x x' γ) (hd : Blocks.d1 x x' ≤ S.L ^ n) :
      Ad (V.hol γ) (f i x') - f i x = Ad (V'.hol γ) (f i x') - f i x := by
    by_cases h₀ : f i x' = 0
    · simp [h₀, Ad]
    have hz (z) (hz : Blocks.d1 x z + Blocks.d1 z x' = Blocks.d1 x x') (μ) : V μ z = V' μ z :=
      h i x' h₀ z ((Blocks.dinf_le_d1 z x').trans (by omega)) μ
    rw [StraightExtension.hol_congr_of γ fun b hb ↦ ?_]
    obtain ⟨h₁, h₂⟩ := between_of_shortest hγ b hb
    obtain ⟨z, μ, _ | _⟩ := b
    · exact congrArg (·⁻¹) (hz _ h₂ μ)
    · exact hz _ h₁ μ
  have hm (y : Bp S) (C : Set (Site (SequenceAverages.N0 S))) :
      {t | ∃ i x x' γ, x ∈ C ∧ x' ∈ C ∧ x ≠ x' ∧ Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1 ∧
        IsShortest x x' γ ∧ t = ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc y.1) ^ (-β) *
          ‖Ad (V.hol γ) (f i x') - f i x‖} =
      {t | ∃ i x x' γ, x ∈ C ∧ x' ∈ C ∧ x ≠ x' ∧ Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1 ∧
        IsShortest x x' γ ∧ t = ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc y.1) ^ (-β) *
          ‖Ad (V'.hol γ) (f i x') - f i x‖} := by
    ext r
    constructor <;> rintro ⟨i, x, x', γ, hx, hx', hne, hd, hγ, rfl⟩ <;>
      refine ⟨i, x, x', γ, hx, hx', hne, hd, hγ, ?_⟩
    · rw [key hγ (hsc y.1 ▸ hd)]
    · rw [key hγ (hsc y.1 ▸ hd)]
  unfold retainedTripleSetHolder
  refine iSup_congr fun y ↦ ?_
  dsimp only
  rw [hm y]

/-- **The norm `‖(K, ψ, p)‖_{β,1}` reads the configuration near the supports of `K` and `ψ`** (Core
`eq:divergence-source-norm`), on a sequence with one layer. -/
theorem retainedTripleSetSourceNorm_congr_of_support (hsc : ∀ x, S.toDomSeq.sc x = n)
    {V V' : Config N (SequenceAverages.N0 S)} (w : Bp S → ℝ)
    (𝔰 : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S))
    (h : ∀ x, ((∃ i j, 𝔰.1 i j x ≠ 0) ∨ 𝔰.2.1 x ≠ 0) →
      ∀ z, Blocks.dinf z x ≤ S.L ^ n → ∀ μ, V μ z = V' μ z) :
    retainedTripleSetSourceNorm Y V w β 𝔰 = retainedTripleSetSourceNorm Y V' w β 𝔰 := by
  unfold retainedTripleSetSourceNorm
  rw [retainedTripleSetHolder_congr_of_support hsc w _ fun i x hx ↦ h x (Or.inl ⟨i.1, i.2, hx⟩),
    retainedTripleSetHolder_congr_of_support hsc w _ fun _ x hx ↦ h x (Or.inr hx)]

/-- **The `1`-form of a source reads the configuration at the bonds next to a site** (Core
`def:differences`): two configurations which agree at the bonds which begin within `a₀` of `x` give
the same value at the bonds which begin at `x`. -/
theorem retainedTripleSource_congr_of_dist {V V' : Config N (SequenceAverages.N0 S)}
    (𝔰 : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) (μ : Fin 4) {x : Site (SequenceAverages.N0 S)}
    (h : ∀ z, dist (S.ef z) (S.ef x) ≤ a0 S → ∀ ν, V ν z = V' ν z) :
    retainedTripleSource V 𝔰 μ x = retainedTripleSource V' 𝔰 μ x := by
  have h₀ : V μ x = V' μ x := h x ((dist_self _).trans_le (a0_pos S).le) μ
  have hK : Ds2 (PairConcrete.aC S) V 𝔰.1 μ x = Ds2 (PairConcrete.aC S) V' 𝔰.1 μ x :=
    Ds2_congr_stencil
      (fun ν _ ↦ h _ ((dist_comm _ _).trans_le (WalkFamilies.dist_ef_sub_unit x ν)) ν)
      fun _ _ ↦ ⟨rfl, rfl⟩
  have hψ : D0 (PairConcrete.aC S) V 𝔰.2.1 μ x = D0 (PairConcrete.aC S) V' 𝔰.2.1 μ x := by
    rw [D0, D0, Dfw, Dfw, h₀]
  exact congrArg₂ (fun A B ↦ A + B + 𝔰.2.2 μ x) hK hψ

variable [NeZero (hS S)] [NeZero S.mT]

/-- **The norm `‖(K, ψ, p)‖_{β,1}` from the five numbers** of Core `eq:local-divergence-size` on the
torus (Core `eq:divergence-source-norm`): on a sequence with one layer `n`, if the five numbers at
the scale `n` are at most `γ`, the norm on any set is at most `5γ`.  The Hölder norms are tested on
all shortest paths in both cases. -/
theorem retainedTripleSetSourceNorm_le_of_isOfSizeOn (hsc : ∀ x, S.toDomSeq.sc x = n)
    {V : Config N (SequenceAverages.N0 S)} {F : SecondEntryForms N (SequenceAverages.N0 S)}
    {γ : ℝ} (hF : F.IsOfSizeOn (S := ChangeOfBase.grid (hS S) S.mT S.k) V univ univ n β γ) :
    retainedTripleSetSourceNorm Y V (fun _ ↦ 1) β (F.K, F.ψ, F.p) ≤ 5 * γ := by
  have ht : 0 < a0 S * (S.L : ℝ) ^ n := mul_pos (a0_pos S) (pow_pos (by exact_mod_cast S.Lpos) n)
  have hγ : 0 ≤ γ := hF.nonneg (mem_univ 0) (mem_univ _)
  have hs : (ChangeOfBase.grid (hS S) S.mT S.k).spacing n = a0 S * (S.L : ℝ) ^ n := by
    rw [ChangeOfBase.grid_spacing_seq S, sp, mul_comm]
  have hLn : (ChangeOfBase.grid (hS S) S.mT S.k).L ^ n = S.L ^ n :=
    congrArg (· ^ n) (L_eq S).symm
  have hpow : (a0 S * (S.L : ℝ) ^ n) ^ (-(-2 : ℝ)) = (a0 S * (S.L : ℝ) ^ n) ^ 2 := by
    rw [neg_neg]; exact_mod_cast Real.rpow_natCast _ 2
  have hpow₃ : (a0 S * (S.L : ℝ) ^ n) ^ (-(-3 : ℝ)) = (a0 S * (S.L : ℝ) ^ n) ^ 3 := by
    rw [neg_neg]; exact_mod_cast Real.rpow_natCast _ 3
  -- The two Hölder norms.
  have hold {ι : Type} {cell : ι → Set (Fin 4 → ℤ)}
      {f : ι → Form0 N (SequenceAverages.N0 S)}
      (hf : ∀ i x, (a0 S * (S.L : ℝ) ^ n) ^ 2 * ‖f i x‖ ≤ γ)
      (hh : HolderBoundOn V univ univ (S.L ^ n) cell f (γ / (a0 S * (S.L : ℝ) ^ n) ^ 2) β) :
      retainedTripleSetHolder Y V (fun _ ↦ 1) β (-2) f ≤ 2 * γ := by
    refine (retainedTripleSetHolder_le_of_forall (V := V) (f := f) hsc rfl
      (M := γ / (a0 S * (S.L : ℝ) ^ n) ^ 2) (c := γ / (a0 S * (S.L : ℝ) ^ n) ^ 2)
      (by positivity) (by positivity) (fun i x _ ↦ (le_div_iff₀' (by positivity)).2 (hf i x))
      fun i x x' γ' _ _ _ hγ' h₀ hd ↦ ?_).trans_eq ?_
    · exact_mod_cast hh i x x' γ' (mem_univ _) (mem_univ _) hγ' h₀ hd fun _ _ ↦ mem_univ _
    · rw [hpow, ← two_mul, mul_left_comm, mul_div_cancel₀ _ (by positivity)]
  have h₁ := hold (fun (i : Fin 4 × Fin 4) x ↦
    hs ▸ hF.K_le x (mem_univ _) i.1 i.2 (subset_univ _)) (hs ▸ hLn ▸ hF.K_holder)
  have h₂ := hold (fun (_ : Unit) x ↦ hs ▸ hF.ψ_le x (mem_univ _) (mem_univ _))
    (hs ▸ hLn ▸ hF.ψ_holder)
  have h₃ : retainedTripleSetValue Y (fun _ ↦ 1) (-3) F.p ≤ γ := by
    refine Real.sSup_le ?_ hγ
    rintro _ ⟨μ, x, -, rfl⟩
    rw [landauSiteWeight, one_mul, vectorBlockSpacing, hsc, hpow₃, ← hs]
    exact hF.p_le (μ, x) (by simp [mem_innerBondsIn]) (mem_univ _)
  unfold retainedTripleSetSourceNorm
  linarith

end WalkLocal

namespace WilsonLoop

open PairConcrete WalkLocal WalkFamilies TensorDivergence CubeGrid

/-- The grid of a sequence of domains (Core `def:lattices`). -/
local notation "grid[" S "]" => ChangeOfBase.grid (hS S) (SeqDom.mT S) (SeqDom.k S)

/-! ### Small tensor divergences near a set, on a sequence with one layer -/

section OneLayer

variable {N : ℕ} {G : GaugeGroup N} {β α B η : ℝ}

/-- The tensor form of Supplement `eq:tensor-form` on a patch reads the configuration at the bonds
which begin within one site of the patch. -/
theorem HasTensorFrame.congr {E : Set (Matrix (Fin N) (Fin N) ℂ)} {C : Scales} {j : ℕ}
    {V V' : Config N C.size} {g : Form1 N C.size} {Y : Finset (Site C.size)}
    (h : HasTensorFrame G E j V g Y α B η) (hV : ∀ x ∈ siteNbhd Y 1, ∀ μ, V μ x = V' μ x) :
    HasTensorFrame G E j V' g Y α B η := by
  obtain ⟨u, T, p, hu, hT⟩ := h
  refine ⟨u, T, p, fun b hb ↦ ?_, hT⟩
  have he := hV b.2 (mem_bondsIn.1 hb).1 b.1
  simpa only [Config.gauge, he] using hu b hb

variable {S : SeqDom} {n : ℕ} [NeZero (hS S)] [NeZero S.mT]

omit [NeZero (hS S)] [NeZero S.mT] in
/-- The distance of two sites in the unit `a_n = L^n a₀`. -/
private theorem dist_ef_le_div_mul_sp {x y : Site (SequenceAverages.N0 S)} {a b : ℕ} (hb : 0 < b)
    (h : b * Blocks.dinf x y ≤ a * S.L ^ n) :
    dist (S.ef x) (S.ef y) ≤ a / b * sp S.L S.k n := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h' : (b : ℝ) * Blocks.dinf x y ≤ a * (S.L : ℝ) ^ n := by exact_mod_cast h
  rw [dist_ef_eq, sp, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (a0_pos S).le
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀' hb').2 h'

/-- The side of the cells of the scale `n` is `L^n`. -/
private theorem side_cells (hn : n ≤ S.k) :
    (grid[S].cells n hn).side = S.L ^ n :=
  congrArg (· ^ n) (L_eq S).symm

/-- The sites next to the patch of a cell of side `a_n` lie within `7a_n/4` of its centre. -/
theorem dist_centre_le_of_mem_siteNbhd_tensorPatch (hn : n ≤ S.k) (hLn : 2 ≤ S.L ^ n)
    {q : (grid[S].cells n hn).Idx} {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ siteNbhd ((grid[S].cells n hn).tensorPatch univ q) 1) :
    dist (S.ef x) (S.ef ((grid[S].cells n hn).centre q)) ≤
      7 / 4 * sp S.L S.k n := by
  have h := four_mul_dinf_centre_le_of_mem_siteNbhd_tensorPatch (by rwa [side_cells]) hx
  rw [side_cells] at h
  exact_mod_cast dist_ef_le_div_mul_sp (by norm_num) h

omit [NeZero (hS S)] [NeZero S.mT] in
/-- A site near a site near `Z` is near `Z`. -/
private theorem exists_dist_le_of_dist_le {Z : Set (Tor (ellT S.L S.mT))} {r r' R : ℝ}
    {x y : Site (SequenceAverages.N0 S)} (hy : ∃ p ∈ Z, dist (S.ef y) p ≤ r)
    (hxy : dist (S.ef x) (S.ef y) ≤ r') (hR : r' + r ≤ R) : ∃ p ∈ Z, dist (S.ef x) p ≤ R :=
  let ⟨p, hp, hd⟩ := hy
  ⟨p, hp, (dist_triangle _ _ _).trans ((add_le_add hxy hd).trans hR)⟩

/-- `28 a₀ ≤ a_n` for `n ≥ 1` and `L ≥ 28`. -/
private theorem mul_a0_le_sp {S : SeqDom} {n : ℕ} (hn₁ : 1 ≤ n) (hL : 28 ≤ S.L) :
    28 * a0 S ≤ sp S.L S.k n :=
  mul_le_mul_of_nonneg_right
    (by exact_mod_cast hL.trans (Nat.le_self_pow (by omega) _)) (a0_pos S).le

/-- **Small tensor divergences near a set, for a gauge field** (Supplement
`lem:tensor-divergence`(i)): if the `1`-form `g` has the tensor form of Supplement `eq:tensor-form`
on the patch of every cell of side `a_n` whose centre is within `a_n` of `Z`, there are forms with
the five numbers of Supplement `lem:tensor-divergence`(iii) on the torus, which vanish beyond
`5a_n/2` from `Z`, and the `1`-form of which is `g` within `4a₀` of `Z`. -/
theorem exists_forms_of_tensorFrames_near (hG : G.LieInput) (hn₁ : 1 ≤ n) (hn : n ≤ S.k)
    (hL : 28 ≤ S.L) {Z : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)}
    (hV : LatticeKappa.IsGField G V) {g : Form1 N (SequenceAverages.N0 S)}
    (hβ : 0 < β) (hβ' : β < 1) (hα : 0 ≤ α) (hB : 0 ≤ B) (hη : 0 ≤ η)
    (hf : ∀ q : (grid[S].cells n hn).Idx,
      (∃ p ∈ Z, dist (S.ef ((grid[S].cells n hn).centre q)) p ≤ sp S.L S.k n) →
        HasTensorFrame (S := grid[S]) G G.lieC n V g
          ((grid[S].cells n hn).tensorPatch univ q) α B η) :
    ∃ (F : SecondEntryForms N (SequenceAverages.N0 S)) (g' : Form1 N (SequenceAverages.N0 S)),
      F.IsFormFrom G.lieC (aC S) V univ g' ∧
      (∀ μ x, (∃ p ∈ Z, dist (S.ef x) p ≤ 4 * a0 S) → g' μ x = g μ x) ∧
      F.IsOfSizeOn (S := grid[S]) V univ univ n β (2 ^ 22 * (1 + CS β) * (1 + α) * B *
        ((a0 S / sp S.L S.k n) ^ (1 - β) + η)) ∧
      ∀ x, (¬∃ p ∈ Z, dist (S.ef x) p ≤ 5 / 2 * sp S.L S.k n) →
        F.ψ x = 0 ∧ (∀ i μ, F.K i μ x = 0) ∧ ∀ μ, F.p μ x = 0 := by
  classical
  let d := grid[S].cells n hn
  have hside : d.side = S.L ^ n := side_cells hn
  have hLn : 28 ≤ S.L ^ n := hL.trans (Nat.le_self_pow (by omega) _)
  have ha := a0_pos S
  have hat := mul_a0_le_sp (S := S) hn₁ hL
  let I : Finset d.Idx :=
    univ.filter fun q ↦ ∃ p ∈ Z, dist (S.ef (d.centre q)) p ≤ sp S.L S.k n
  have hI : I ⊆ d.inner univ := fun q _ ↦ mem_inner.2 (subset_univ _)
  obtain ⟨F, hF, hsize, -, hzero⟩ := exists_forms_of_tensorFrames G
    ((G.lieCSubmodule hG).restrictScalars ℝ) (fun _ hW _ ↦ GaugeGroup.Ad_mem_lieC_of_mem hW)
    grid[S] n hn univ isUnion_univ (by change 6 ≤ d.side; omega) V g
    (fun b _ ↦ hV b.1 b.2) hβ hβ' hα hB hη I hI fun q hq ↦ hf q (mem_filter.1 hq).2
  rw [ChangeOfBase.grid_spacing_zero_seq] at hF
  rw [tensorDivergenceSize, ChangeOfBase.grid_spacing_seq, ChangeOfBase.grid_spacing_seq,
    S.sp_zero] at hsize
  refine ⟨F, _, hF, fun μ x hx ↦ ?_, hsize, fun x hx ↦ ?_⟩
  · -- Near `Z` the weights of the cells in `I` sum to one.
    suffices hsum : ∑ q ∈ I, d.tensorPartition univ q x = 1 from
      (congrArg (· • g μ x) hsum).trans (one_smul _ _)
    rw [← sum_tensorPartition (d := d) isUnion_univ (by omega)
      (subset_siteNbhd univ 1 (mem_univ x))]
    refine sum_subset hI fun q _ hq ↦ by_contra fun hne ↦ hq ?_
    have hd := six_mul_dinf_centre_le_of_tensorPartition_ne_zero hne
    rw [hside] at hd
    exact mem_filter.2 ⟨mem_univ _, exists_dist_le_of_dist_le hx
      ((dist_comm _ _).trans_le (dist_ef_le_div_mul_sp (by norm_num) hd))
      (by push_cast; linarith)⟩
  · refine hzero x (mem_univ x) fun q hq ↦ lt_of_not_ge fun hd ↦ hx ?_
    have h₂ := two_mul_dinf_centre_le_of_cellDist_le hd
    rw [side_cells] at h₂
    exact exists_dist_le_of_dist_le (mem_filter.1 hq).2
      (dist_ef_le_div_mul_sp (by norm_num) h₂) (by push_cast; linarith)

/-- **Small tensor divergences near a set** (Supplement `lem:tensor-divergence`(i)), on a sequence
with one layer `n ≥ 1`.  Let the configuration `U` have values in `G` within `4a_n` of `Z`, and let
the `1`-form `g` have the tensor form of Supplement `eq:tensor-form` on the patch of every cell of
side `a_n` whose centre is within `a_n` of `Z`.  Then `g` is, at the bonds which begin within `4a₀`
of `Z`, the `1`-form of a source with values in `𝔤ᶜ` which vanishes off every set `Y` containing the
sites within `4a_n` of `Z`, and whose norm on `Y` has the factor `(a₀/a_n)^{1-β} + η`. -/
theorem exists_source_of_tensorFrames [NeZero N] (hG : G.LieInput) (h : S.IsFull n)
    (hn₁ : 1 ≤ n) (hn : n ≤ S.k) (hL : 28 ≤ S.L) {Z Y : Set (Tor (ellT S.L S.mT))}
    {U : Config N (SequenceAverages.N0 S)} {g : Form1 N (SequenceAverages.N0 S)}
    (hβ : 0 < β) (hβ' : β < 1) (hα : 0 ≤ α) (hB : 0 ≤ B) (hη : 0 ≤ η)
    (hU : ∀ x, (∃ p ∈ Z, dist (S.ef x) p ≤ 4 * sp S.L S.k n) → ∀ μ, U μ x ∈ G.carrier)
    (hY : ∀ x, (∃ p ∈ Z, dist (S.ef x) p ≤ 4 * sp S.L S.k n) → S.ef x ∈ Y)
    (hf : ∀ q : (grid[S].cells n hn).Idx,
      (∃ p ∈ Z, dist (S.ef ((grid[S].cells n hn).centre q)) p ≤ sp S.L S.k n) →
        HasTensorFrame (S := grid[S]) G G.lieC n U g
          ((grid[S].cells n hn).tensorPatch univ q) α B η) :
    ∃ t, RetainedTripleSetLieSource (S := S) (G := G) Y t ∧
      retainedTripleSetSourceNorm (S := S) Y U (fun _ ↦ 1) β t ≤
        5 * (2 ^ 22 * (1 + CS β) * (1 + α) * B * ((a0 S / sp S.L S.k n) ^ (1 - β) + η)) ∧
      ∀ μ x, (∃ p ∈ Z, dist (S.ef x) p ≤ 4 * a0 S) →
        retainedTripleSource (S := S) U t μ x = g μ x := by
  classical
  have ht : 0 < sp S.L S.k n := Lattices.sp_pos S.Lpos n
  have hat := mul_a0_le_sp (S := S) hn₁ hL
  have hLn : 2 ≤ S.L ^ n := (by omega : 2 ≤ S.L).trans (Nat.le_self_pow (by omega) _)
  -- Replace `U` by `1` at the bonds where it does not lie in `G`.
  let V : Config N (SequenceAverages.N0 S) := fun μ x ↦ if U μ x ∈ G.carrier then U μ x else 1
  have hV : LatticeKappa.IsGField G V := fun μ x ↦ by
    by_cases hx : U μ x ∈ G.carrier
    · simpa only [V, ite_eq_left hx] using hx
    · simpa only [V, ite_eq_right hx] using G.carrier.one_mem
  have hUV (x) (hx : ∃ p ∈ Z, dist (S.ef x) p ≤ 4 * sp S.L S.k n) (μ) : U μ x = V μ x :=
    (ite_eq_left (hU x hx μ)).symm
  obtain ⟨F, g', hF, hg', hsize, hzero⟩ := exists_forms_of_tensorFrames_near hG hn₁ hn hL hV
    hβ hβ' hα hB hη fun q hq ↦ (hf q hq).congr fun x hx ↦ hUV x
      (exists_dist_le_of_dist_le hq (dist_centre_le_of_mem_siteNbhd_tensorPatch hn hLn hx)
        (by linarith))
  have hu (x) : x ∈ siteNbhd (univ : Finset (Site (SequenceAverages.N0 S))) 1 :=
    subset_siteNbhd _ _ (mem_univ x)
  refine ⟨(F.K, F.ψ, F.p), ⟨⟨fun i j x ↦ hF.K_mem x (hu x) i j,
    fun i j x ↦ hF.K_antisymm x (hu x) j i, fun x ↦ hF.ψ_mem x (hu x),
    fun i x ↦ hF.p_mem x (mem_univ x) i⟩, fun x hx ↦ ?_⟩, ?_, fun μ x hx ↦ ?_⟩
  · obtain ⟨hψ, hK, hp⟩ := hzero x fun hx' ↦ hx (hY x
      (exists_dist_le_of_dist_le hx' (dist_self _).le (by linarith)))
    exact ⟨hK, hψ, hp⟩
  · -- A path of length `≤ a_n` from the support of the forms runs where `U = V`.
    rw [retainedTripleSetSourceNorm_congr_of_support (V' := V) h.sc_eq _ _ fun x hx z hz ↦
      hUV z (exists_dist_le_of_dist_le (by_contra fun hfar ↦ ?_)
        (dist_ef_le_div_mul_sp (n := n) (a := 1) one_pos (by rwa [one_mul, one_mul]))
        (by push_cast; linarith : _ + 5 / 2 * sp S.L S.k n ≤ _))]
    · exact retainedTripleSetSourceNorm_le_of_isOfSizeOn h.sc_eq hsize
    · obtain ⟨hψ, hK, -⟩ := hzero x hfar
      rcases hx with ⟨i, j, hx⟩ | hx
      exacts [hx (hK i j), hx hψ]
  · rw [retainedTripleSource_congr_of_dist (V' := V) _ μ fun z hz ↦
      hUV z (exists_dist_le_of_dist_le hx hz (by linarith)), ← hg' μ x hx]
    exact (hF.eq x (mem_univ x) μ).symm

end OneLayer

/-! ### Run A of a step of two runs -/

namespace TwoRunStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The tensor form of a `1`-form `g` of run A near a site `x₀`** (Supplement `eq:tensor-form`):
in the gauge `v`, and within the distance `R` of `x₀`, the configuration `Ũ` has values in `G` and
is within `δ a₀/a_n` of `1`, and `Ad_v g` is the divergence of the tensor `Υ`, which need not be
antisymmetric, up to the `1`-form `q`.  The tensor is bounded by `B a₀ a_n^{-3}` and `q` by
`B η a_n^{-3}`, and both have values in `𝔤ᶜ`.  The differences are those of the trivial
configuration. The source takes `δ = 1`, with the gauge bound on `□̃⁹` and the equation and
the bound on `p̃` (here `q`) on `□̃⁸`. Here one radius `R` serves both regions. -/
structure IsTensorFormNear (T : TwoRunStep hG ν) (g : Form1 N (SequenceAverages.N0 T.A))
    (v : Site (SequenceAverages.N0 T.A) → GLN)
    (Υ : Form2 N (SequenceAverages.N0 T.A)) (q : Form1 N (SequenceAverages.N0 T.A))
    (x₀ : Site (SequenceAverages.N0 T.A)) (R δ B η : ℝ) : Prop where
  /-- The gauge has values in `G`. -/
  mem : ∀ x, v x ∈ G.carrier
  /-- `Ũ^v` has values in `G` and `‖Ũ^v - 1‖ ≤ δ a₀/a_n` near `x₀`. -/
  flat : ∀ ρ x, dist (T.A.ef x) (T.A.ef x₀) ≤ R →
    (T.quadA.U.gauge v) ρ x ∈ G.carrier ∧
    ‖((T.quadA.U.gauge v) ρ x : Mat) - 1‖ ≤ δ * (a0 T.A / T.spacing)
  /-- The tensor has values in `𝔤ᶜ`. -/
  tensor_mem : ∀ ρ μ x, Υ ρ μ x ∈ G.lieC
  /-- `a_n³ ‖Υ‖_∞ ≤ B a₀`. -/
  tensor_le : ∀ ρ μ x, T.spacing ^ 3 * ‖Υ ρ μ x‖ ≤ B * a0 T.A
  /-- The `1`-form `q` has values in `𝔤ᶜ` near `x₀`. -/
  value_mem : ∀ μ x, dist (T.A.ef x) (T.A.ef x₀) ≤ R → q μ x ∈ G.lieC
  /-- `a_n³ ‖q‖_∞ ≤ B η` near `x₀`. -/
  value_le : ∀ μ x, dist (T.A.ef x) (T.A.ef x₀) ≤ R → T.spacing ^ 3 * ‖q μ x‖ ≤ B * η
  /-- `(Ad_v g)_μ = ∑_ρ ∂*_ρ Υ_{ρμ} + q_μ` near `x₀`. -/
  eq : ∀ μ x, dist (T.A.ef x) (T.A.ef x₀) ≤ R →
    Ad (v x) (g μ x) = Ds1 (aC T.A) 1 (fun ρ ↦ Υ ρ μ) x + q μ x

/-- **The tensor form near a site gives the frame of a patch** of Supplement
`lem:tensor-divergence`(iii), if the patch and the sites next to it lie in the ball. -/
theorem IsTensorFormNear.hasTensorFrame {T : TwoRunStep hG ν} [NeZero (hS T.A)] [NeZero T.A.mT]
    {g : Form1 N (SequenceAverages.N0 T.A)}
    {v : Site (SequenceAverages.N0 T.A) → GLN} {Υ : Form2 N (SequenceAverages.N0 T.A)}
    {q : Form1 N (SequenceAverages.N0 T.A)} {x₀ : Site (SequenceAverages.N0 T.A)} {R δ B η : ℝ}
    (h : T.IsTensorFormNear g v Υ q x₀ R δ B η) {P : Finset (Site (SequenceAverages.N0 T.A))}
    (hP : ∀ x ∈ siteNbhd P 1, dist (T.A.ef x) (T.A.ef x₀) ≤ R) :
    HasTensorFrame (S := grid[T.A]) G G.lieC T.n T.quadA.U g P δ B η := by
  have h₀ : grid[T.A].spacing 0 = a0 T.A := by
    rw [ChangeOfBase.grid_spacing_seq, T.A.sp_zero]
  have h₁ : grid[T.A].spacing T.n = T.spacing :=
    ChangeOfBase.grid_spacing_seq T.A T.n
  unfold HasTensorFrame
  rw [h₀, h₁]
  refine ⟨fun x ↦ ⟨v x, h.mem x⟩, Υ, q, fun b hb ↦ ?_,
    fun ρ μ x ↦ ⟨h.tensor_mem ρ μ x, h.tensor_le ρ μ x⟩, fun x hx μ ↦ ?_⟩
  · rw [mul_div_assoc]
    exact (h.flat b.1 b.2 (hP _ (mem_bondsIn.1 hb).1)).2
  · have hx' := hP x (subset_siteNbhd _ _ hx)
    exact ⟨h.value_mem μ x hx', h.value_le μ x hx', h.eq μ x hx'⟩

/-- **The margin of `Y(σ)` for run A** (Core `def:parameter-operators`(i)): the sites of run A
within `4a_n` of `Z(σ)` lie in `Y(σ)`. -/
theorem IsParameter.mem_region_of_dist_zA {T : TwoRunStep hG ν}
    {Yc : Set (Tor (ellT T.A.L T.A.mT))} {σ : Finset (Tor (ellT T.A.L T.A.mT))}
    {s : Tor (ellT T.A.L T.A.mT) → ℂ} (hs : T.IsParameter Yc σ s)
    {x : Site (SequenceAverages.N0 T.A)}
    (hx : ∃ p ∈ T.zA Yc σ, dist (T.A.ef x) p ≤ 4 * T.spacing) :
    T.A.ef x ∈ ParameterFamilies.region T.A T.m T.n Yc σ := by
  obtain ⟨p, hp, hd⟩ := hx
  obtain ⟨z, hz⟩ := T.shift.exists_fine_ef_eq x
  have ht := T.spacing_pos
  rw [← hz]
  refine hs.fine_mem_region_of_dist (x := x) (T.isFullA.mem_enlargement_of_dist hp (hd.trans ?_))
    (by rw [hz, dist_self]; positivity)
  have := T.A.sp_mono (Nat.le_succ T.n)
  unfold spacing
  linarith

section TensorSource

variable (T : TwoRunStep hG ν) {Yc : Set (Tor (ellT T.A.L T.A.mT))}
  {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}
  {g : Form1 N (SequenceAverages.N0 T.A)} {B η : ℝ}

/-- The frame construction of Supplement `lem:tensor-divergence`(i) needs `Ũ ∈ G` only
within `4a_n` of `Z(σ)` and a frame covering each patch and its neighbours. -/
private theorem exists_source_of_isTensorFormNear_of_mem (hs : T.IsParameter Yc σ s)
    (hB : 0 ≤ B) (hη : 0 ≤ η) {R : ℝ} (hR : 7 / 4 * T.spacing ≤ R)
    (hg : ∀ x₀, (∃ p ∈ T.zA Yc σ, dist (T.A.ef x₀) p ≤ T.spacing) →
      ∃ v Υ q, T.IsTensorFormNear g v Υ q x₀ R 1 B η)
    (hU : ∀ x, (∃ p ∈ T.zA Yc σ, dist (T.A.ef x) p ≤ 4 * T.spacing) →
      ∀ μ, T.quadA.U μ x ∈ G.carrier) :
    ∃ t, RetainedTripleSetLieSource (S := T.A) (G := G)
        (ParameterFamilies.region T.A T.m T.n Yc σ) t ∧
      retainedTripleSetSourceNorm (S := T.A) (ParameterFamilies.region T.A T.m T.n Yc σ)
        T.quadA.U (fun _ ↦ 1) ν.β t ≤
          5 * (2 ^ 22 * (1 + CS ν.β) * 2) * B * ((a0 T.A / T.spacing) ^ (1 - ν.β) + η) ∧
      ∀ μ x, (∃ z ∈ T.zA Yc σ, dist (T.A.ef x) z ≤ 4 * a0 T.A) →
        retainedTripleSource (S := T.A) T.quadA.U t μ x = g μ x := by
  have := ChangeOfBase.neZero_hS T.A
  have := ChangeOfBase.neZero_mT T.A
  have hLn : 2 ≤ T.A.L ^ T.n :=
    (by have := T.twelve_le_L; omega : 2 ≤ T.A.L).trans
      (Nat.le_self_pow (by have := T.one_le_n; omega) _)
  obtain ⟨t, htL, htn, hte⟩ := exists_source_of_tensorFrames hG T.isFullA T.one_le_n T.n_le
    T.setting.L_ge ν.β_pos ν.β_lt_one zero_le_one hB hη hU
    (fun x hx ↦ hs.mem_region_of_dist_zA hx) fun q hq ↦
      let ⟨_, _, _, h⟩ := hg _ hq
      h.hasTensorFrame fun x hx ↦
        (dist_centre_le_of_mem_siteNbhd_tensorPatch T.n_le hLn hx).trans hR
  exact ⟨t, htL, htn.trans_eq (by unfold spacing; ring), hte⟩

/-- **Small tensor divergences for every step** (Supplement `lem:tensor-divergence`(i),
`def:two-run-step`(iv)). A ball of radius `13a_n/4` about a site within `a_n` of `Z(σ)` lies
inside the corresponding `□̃⁵` since `M_w ≥ 28`. The gauge bounds on these balls supply `Ũ ∈ G`
within `4a_n` of `Z(σ)` without further smallness of `α` or closedness of `G.mats`. The source
equation holds at bonds beginning within `4a₀` of `Z(σ)`. -/
theorem exists_source_of_isTensorFormNear_of_largeRadius (hs : T.IsParameter Yc σ s)
    (hB : 0 ≤ B) (hη : 0 ≤ η)
    (hg : ∀ x₀, (∃ p ∈ T.zA Yc σ, dist (T.A.ef x₀) p ≤ T.spacing) →
      ∃ v Υ q, T.IsTensorFormNear g v Υ q x₀ (13 / 4 * T.spacing) 1 B η) :
    ∃ t, RetainedTripleSetLieSource (S := T.A) (G := G)
        (ParameterFamilies.region T.A T.m T.n Yc σ) t ∧
      retainedTripleSetSourceNorm (S := T.A) (ParameterFamilies.region T.A T.m T.n Yc σ)
        T.quadA.U (fun _ ↦ 1) ν.β t ≤
          5 * (2 ^ 22 * (1 + CS ν.β) * 2) * B * ((a0 T.A / T.spacing) ^ (1 - ν.β) + η) ∧
      ∀ μ x, (∃ z ∈ T.zA Yc σ, dist (T.A.ef x) z ≤ 4 * a0 T.A) →
        retainedTripleSource (S := T.A) T.quadA.U t μ x = g μ x := by
  have ht := T.spacing_pos
  refine T.exists_source_of_isTensorFormNear_of_mem hs hB hη (R := 13 / 4 * T.spacing)
    (by linarith) hg ?_
  rintro x ⟨p, hp, hd⟩ μ
  -- Leave a margin of `a_n/8` on each side for rounding to a site of run A.
  obtain ⟨z, hzx, hzp⟩ := (GridMaps.exists_near_both_iff
    (a := 25 / 8 * T.spacing) (b := 7 / 8 * T.spacing) (by positivity) (by positivity)
    (T.A.ef x) p).2 (by linarith)
  obtain ⟨x₀, hx₀⟩ := GridMaps.exists_fine_near T.A z
  rw [← dist_eq_norm] at hx₀
  have ha : 28 * a0 T.A ≤ T.spacing := mul_a0_le_sp T.one_le_n T.setting.L_ge
  have hp₀ : dist (T.A.ef x₀) p ≤ T.spacing :=
    (dist_triangle_left _ _ z).trans (by linarith only [hx₀, hzp, ha, ht])
  have hx : dist (T.A.ef x) (T.A.ef x₀) ≤ 13 / 4 * T.spacing :=
    (dist_triangle_left _ _ z).trans (by linarith only [hzx, hx₀, ha, ht])
  obtain ⟨v, _, _, hv⟩ := hg x₀ ⟨p, hp, hp₀⟩
  have hmem := (hv.flat μ x hx).1
  rwa [Config.gauge, G.carrier.mul_mem_cancel_right (G.carrier.inv_mem (hv.mem _)),
    G.carrier.mul_mem_cancel_left (hv.mem _)] at hmem

end TensorSource

variable (hG ν) in
/-- **Small tensor divergences near `Z(σ)`** (Supplement `lem:tensor-divergence`(i), used for
`prop:two-run-gradients`): for `α ≤ c`, if the `1`-form `g` of run A has the tensor form
`IsTensorFormNear` with the numbers `B` and `η` on the ball of radius `7a_n/4` about every site
within `a_n` of `Z(σ)`, there is a source `𝔱 = (K', ψ', p')` with values in `𝔤ᶜ`, zero off `Y(σ)`,
with `D*_Ũ K' + D_Ũ ψ' + p' = g` at the bonds which begin within `4a₀` of `Z(σ)` and
`‖𝔱‖_{β,1} ≤ C B ((a₀/a_n)^{1-β} + η)` on `Y(σ)`.  The source asks for frames on all cubes
`□̃⁹ ⊆ Y(σ)`. The explicit constant comes from `exists_source_of_tensorFrames` with flatness
parameter `1`, giving `C = 5 · 2²² · (1 + C_S(β)) · 2`. -/
theorem exists_source_of_isTensorFormNear (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ (g : Form1 N (SequenceAverages.N0 T.A)) {B η : ℝ}, 0 ≤ B → 0 ≤ η →
        (∀ x₀, (∃ p ∈ T.zA Yc σ, dist (T.A.ef x₀) p ≤ T.spacing) →
          ∃ v Υ q, T.IsTensorFormNear g v Υ q x₀ (7 / 4 * T.spacing) 1 B η) →
        ∃ t, RetainedTripleSetLieSource (S := T.A) (G := G)
            (ParameterFamilies.region T.A T.m T.n Yc σ) t ∧
          retainedTripleSetSourceNorm (S := T.A) (ParameterFamilies.region T.A T.m T.n Yc σ)
            T.quadA.U (fun _ ↦ 1) ν.β t ≤ C * B * ((a0 T.A / T.spacing) ^ (1 - ν.β) + η) ∧
          ∀ μ x, (∃ z ∈ T.zA Yc σ, dist (T.A.ef x) z ≤ 4 * a0 T.A) →
            retainedTripleSource (S := T.A) T.quadA.U t μ x = g μ x := by
  obtain ⟨c, hc, _, -, H⟩ := exists_quadA_mem_carrier_and_plaq_sub_one_le hG ν hGc
  have hCS := LocalLaplacian.CS_pos ν.β_pos ν.β_lt_one
  refine ⟨c, hc, 5 * (2 ^ 22 * (1 + CS ν.β) * 2), by positivity,
    fun T hT Yc σ s hs g B η hB hη hg ↦ ?_⟩
  refine T.exists_source_of_isTensorFormNear_of_mem hs hB hη le_rfl hg ?_
  rintro x ⟨p, hp, hd⟩ μ
  have ht := T.spacing_pos
  refine (H T hT x fun z hz ↦ hs.fine_mem_of_dist_zB (T.zA_subset_zB hs hp) ?_).1 μ
  linarith [dist_triangle (T.shift.fine.ef z) (T.A.ef x) p, T.a0_le_spacing]

end TwoRunStep

end WilsonLoop

end CoreLean
