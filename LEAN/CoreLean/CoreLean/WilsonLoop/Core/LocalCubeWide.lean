module

public import CoreLean.WilsonLoop.Core.LocalCubeMargin
import CoreLean.GWB2c

/-!
# Wide Dirichlet domains and small fields on the local cubes of two runs

## Main definitions

* `WilsonLoop.IsSmallNear`: the Dirichlet domain is wide for the sequence, and the field is small
  within two spacings of the largest layer around the domain.

## Main statements

* `Lattices.SeqDom.IsLocalShift.dir_wide`: run A's Dirichlet domain is wide if the separation of
  the sequence is at least five spacings of `T^{(1)}`.
* `WalkLocal.cubeSpec_wide`: the Dirichlet ball of a local sequence is wide, for any centre.
* `onLocalCubes_isSmallNear`: on the local cubes both runs satisfy `IsSmallNear`.

## Implementation notes

`IsSmallNear` says nothing about the field away from the domain. The scale `j` of smallness is at
most one below the largest layer. A larger `j` asks for a smaller field on a larger region.

The two domains are wide for different reasons. That of run A is a union of cells, separated from
the next domain of its sequence by more than `L ^ e` fine spacings. That of run B is a ball, whose
radius exceeds the next one by `2 L ^ e` fine spacings.

## References

Supplement `def:two-local-sequences`(ii), (iii), Core `def:dirichlet-domain`(iii),
`def:walk-cubes`, `lem:cube-small-field`.
-/

public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices MultiscaleAverages SequenceOperators WalkLocal SFBounds

/-- Run A's Dirichlet domain is wide (Core `def:dirichlet-domain`(iii)) as soon as the separation
of the sequence is at least five spacings of `T^{(1)}`, since it contains the neighbourhood of
this width of the next domain ([WL] `eq:shared-shells`). -/
theorem Lattices.SeqDom.IsLocalShift.dir_wide {S : SeqDom} (s : S.IsLocalShift) (hk : 0 < S.k)
    (hR : 5 * S.L ≤ S.R * S.L ^ S.mM) : WideDom S s.dir := by
  intro x y hy hxy
  by_contra hx
  have hsep := s.sep hk ⟨S.ef x, hx⟩ ⟨S.ef y, hy⟩
  refine hsep.not_ge ((setDist_le (show S.ef x ∈ s.Eᶜ from hx) hy).trans ?_)
  rw [WalkFamilies.dist_ef_le_dinf, show sp S.L S.k 0 = eta S.L S.k by simp [sp]]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hxy.trans hR) (eta_pos S.Lpos).le

namespace WalkLocal

variable (S : SeqDom) {e m b : ℕ} (hme : m + 1 ≤ e) (heM : e + 1 ≤ S.mM)
  {j : ℕ} (hj : j ≤ S.k) (c : Tor (ellT S.L S.mT))

/-- The Dirichlet ball of a local sequence at a positive scale is wide, for any centre
(Core `lem:cube-small-field`(ii); `cubeDir_wide` is the case of a cube of the walks). -/
theorem cubeSpec_wide (he : 2 ≤ e) (hj₀ : 0 < j) :
    WideDom (cubeSpec S e m b hme heM j hj c).toSeqDom
      (S.ef ⁻¹' (cubeSpec S e m b hme heM j hj c).tgt 0) := by
  let D := cubeSpec S e m b hme heM j hj c
  intro (x : Site (SequenceAverages.N0 S)) (y : Site (SequenceAverages.N0 S)) hy
    (hxy : Blocks.dinf x y ≤ 5 * S.L)
  have hyc : dist (S.ef y) D.c ≤ D.ρ 1 :=
    D.tgt_subset_closedBall hj₀ (D.Ωl_subset_tgt one_ne_zero hy)
  have hL : 5 * (S.L : ℝ) ≤ 2 * (S.L : ℝ) ^ e := by
    have h₂ := Nat.pow_le_pow_right S.Lpos he
    have h₃ := S.three_le_L
    exact_mod_cast (by nlinarith : 5 * S.L ≤ 2 * S.L ^ e)
  have hxy' : dist (S.ef x) (S.ef y) ≤ 2 * (S.L : ℝ) ^ e * sp S.L S.k 0 := by
    rw [WalkFamilies.dist_ef_le_dinf, show sp S.L S.k 0 = eta S.L S.k by simp [sp]]
    exact mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast hxy) hL) (eta_pos S.Lpos).le
  change S.ef x ∈ D.tgt 0
  rw [D.tgt_zero_eq_closedBall, Metric.mem_closedBall, ← cubeSpec_ρ_one_add S hme heM hj c hj₀]
  linarith [dist_triangle (S.ef x) (S.ef y) D.c]

/-- Two spacings of the last possible layer `j + 1` around the sites within one step of the
Dirichlet ball stay in the sixth further enlargement of the cube
(Supplement `def:two-local-sequences`(iii)). -/
theorem mem_tcube_of_mem_nearD {x z : Site (SequenceAverages.N0 S)}
    (hx : x ∈ nearD S (S.ef ⁻¹' (cubeSpec S e m b hme heM j hj c).tgt 0))
    (hz : dist (S.ef z) (S.ef x) ≤ 2 * sp S.L S.k (j + 1)) : z ∈ tcube S j c (b + 6) := by
  obtain ⟨y, hy, hxy⟩ := hx
  refine mem_tcube_of_dist_le S hme heM hj c y z hy ?_
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  have hxy' : dist (S.ef x) (S.ef y) ≤ sp S.L S.k j := by
    rw [WalkFamilies.dist_ef_le_dinf]
    have h₀ : eta S.L S.k ≤ sp S.L S.k j := by simpa [sp] using S.sp_mono (Nat.zero_le j)
    have h₁ : (Blocks.dinf x y : ℝ) ≤ 1 := by exact_mod_cast hxy
    exact (mul_le_of_le_one_left (eta_pos S.Lpos).le h₁).trans h₀
  have hM : 2 * (S.L : ℝ) + 1 ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by
    have h₂ := Nat.pow_le_pow_right S.Lpos (by omega : 2 ≤ S.mM)
    have h₃ := S.three_le_L
    exact_mod_cast (by nlinarith : 2 * S.L + 1 ≤ S.L ^ S.mM)
  rw [SeqDom.sp_succ] at hz
  calc dist (S.ef z) (S.ef y) ≤ 2 * (S.L * sp S.L S.k j) + sp S.L S.k j :=
        (dist_triangle _ _ _).trans (add_le_add hz hxy')
    _ = (2 * (S.L : ℝ) + 1) * sp S.L S.k j := by ring
    _ ≤ sM S j := mul_le_mul_of_nonneg_right hM hsp.le

end WalkLocal

namespace WilsonLoop

variable {N : ℕ}

/-- **Small fields near a wide Dirichlet domain.** The domain of the fine sites in `Ω` contains
the `5L`-neighbourhood of the first domain of the sequence (Core `def:dirichlet-domain`(iii)). At
a scale `j` with no layer above `j + 1`, the field is small with the number `α` in the sense of
Core `def:walk-cubes`(iv) on a set that contains the sites within two spacings of `T^{(j+1)}` of
the domain and of its neighbours. These are the hypotheses on the domain and the field of one run
in Supplement `def:two-local-sequences`(ii), (iii). The field is arbitrary elsewhere. -/
structure IsSmallNear (S : SeqDom) (G : GaugeGroup N) (V : Config N (SequenceAverages.N0 S))
    (Ω : Set (Tor (ellT S.L S.mT))) (α : ℝ) : Prop where
  /-- The Dirichlet domain is wide. -/
  wide : WideDom S (S.ef ⁻¹' Ω)
  /-- The field is small within two spacings of the largest layer around the domain. -/
  small : ∃ j Q, SmallOn G S j Q V α 0 ∧ (∀ x, S.toDomSeq.sc x ≤ j + 1) ∧
    ∀ x ∈ nearD S (S.ef ⁻¹' Ω), ∀ z, dist (S.ef z) (S.ef x) ≤ 2 * sp S.L S.k (j + 1) → z ∈ Q

/-- The smallness of Supplement `def:two-local-sequences`(iii) persists under larger bounds. -/
theorem IsSmallNear.mono {S : SeqDom} {G : GaugeGroup N} {V : Config N (SequenceAverages.N0 S)}
    {Ω : Set (Tor (ellT S.L S.mT))} {α α' : ℝ} (h : IsSmallNear S G V Ω α) (hα : α ≤ α') :
    IsSmallNear S G V Ω α' := by
  obtain ⟨j, Q, hs, hj, hQ⟩ := h.small
  exact ⟨h.wide, j, Q, hs.le_params hα le_rfl, hj, hQ⟩

/-- The trivial field is small near every wide domain (Core `def:walk-cubes`(iv)). -/
theorem isSmallNear_one {S : SeqDom} (G : GaugeGroup N) {Ω : Set (Tor (ellT S.L S.mT))} {α : ℝ}
    (hW : WideDom S (S.ef ⁻¹' Ω)) (hα : 0 ≤ α) : IsSmallNear S G (fun _ _ ↦ 1) Ω α := by
  refine ⟨hW, S.k, Set.univ, ?_, fun x ↦ (S.toDomSeq.sc_le x).trans (Nat.le_succ _),
    fun _ _ _ _ ↦ Set.mem_univ _⟩
  refine ⟨fun _ _ ↦ 1, 0, 0, fun _ ↦ 1, fun _ ↦ G.carrier.one_mem, fun _ _ ↦ G.zero_mem_lie,
    fun _ _ ↦ GaugeGroup.lie_subset_lieC G.zero_mem_lie, ?_, ?_, ?_, ?_⟩ <;>
  simp [Config.gauge, Ad, hα]

end WilsonLoop

open WilsonLoop

namespace Lattices.SeqDom.IsLocalShift

variable {N : ℕ} {S : SeqDom} (s : S.IsLocalShift) (b : ℕ) {e m : ℕ} (hme : m + 1 ≤ e)
  (heM : e + 1 ≤ S.mM) {j : ℕ} (hj : j ≤ S.k) (c : Tor (ellT S.L S.mT)) (hj₀ : 0 < j)

local notation "B" => s.cubeShift b hme heM hj c hj₀
local notation "LA" => cubeSpec S e m b hme heM j hj c
local notation "LB" => cubeSpec s.fine e m b hme heM (j + 1) (Nat.succ_le_succ hj) c

/-- Run A on a local cube (Supplement `def:two-local-sequences`(ii), (iii)): its Dirichlet domain
is wide, and a field small on the cube enlarged by `b + 9` layers is small near it. -/
theorem cubeShift_isSmallNear_coarse {G : GaugeGroup N} {V : Config N (SequenceAverages.N0 S)}
    {α : ℝ} (hL : 5 ≤ S.L) (he : 2 ≤ e) (hV : SmallOn G S j (tcube S j c (b + 9)) V α 0) :
    IsSmallNear (LA).toSeqDom G V (B).E α where
  wide := by
    refine (B).dir_wide (hj₀.trans_le hj) ?_
    change 5 * S.L ≤ S.L ^ (e - m) * S.L ^ m
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
    calc 5 * S.L ≤ S.L ^ 2 := by nlinarith
      _ ≤ S.L ^ e := Nat.pow_le_pow_right S.Lpos he
  small := by
    refine ⟨j, _, hV, (LA).sc_le_succ, fun x ⟨y, hy, hxy⟩ z hz ↦ ?_⟩
    exact tcube_mono S j c (by omega) (mem_tcube_of_mem_nearD S hme heM hj c
      ⟨y, s.cubeShift_E_subset b hme heM hj c hj₀ hy, hxy⟩ hz)

/-- Run B on a local cube (Supplement `def:two-local-sequences`(ii), (iii)): its Dirichlet ball is
wide, and a field small on the cube enlarged by `b + 9` layers is small near it. -/
theorem cubeShift_isSmallNear_fine {G : GaugeGroup N}
    {U : Config N (SequenceAverages.N0 s.fine)} {α : ℝ} (he : 2 ≤ e)
    (hU : SmallOn G s.fine (j + 1) (tcube s.fine (j + 1) c (b + 9)) U α 0) :
    IsSmallNear (B).fine G U ((LB).tgt 0) α where
  wide := cubeSpec_wide s.fine hme heM (Nat.succ_le_succ hj) c he (Nat.succ_pos j)
  small := ⟨j + 1, _, hU, s.cubeShift_sc_le b hme heM hj c hj₀, fun _ hx _ hz ↦
    tcube_mono s.fine (j + 1) c (by omega)
      (mem_tcube_of_mem_nearD s.fine hme heM (Nat.succ_le_succ hj) c hx hz)⟩

end Lattices.SeqDom.IsLocalShift

namespace WilsonLoop

/-- On the local cubes of Supplement `def:two-local-sequences` the Dirichlet domains of both runs
are wide and the two fields are small near them, with the number `α` of the cubes. This holds for
every enlargement `b` and needs only `L ≥ 5` and `e ≥ 2`. The Dirichlet domain of run B is given
by a subset of the torus, as `IsSmallNear` requires. That of run A is the preimage of `t.E`. -/
theorem onLocalCubes_isSmallNear {N : ℕ} (G : GaugeGroup N) (L : ℕ) (hL : 5 ≤ L) (α δ : ℝ) :
    OnLocalCubes G L 0 2 0 α δ fun {T} _ t U D ↦
      (∃ Ω, D = t.fine.ef ⁻¹' Ω ∧ IsSmallNear t.fine G U Ω α) ∧
      (T.ef ⁻¹' t.E = t.dir ∧
        IsSmallNear T G (firstAverage (fun _ ↦ True) (fun W ↦ LogM W.val) U) t.E α) := by
  intro S hSL s e m b hme heM j hj hj₀ c U _ he _ _ _ _ hU hV
  exact ⟨⟨_, rfl, s.cubeShift_isSmallNear_fine b hme heM hj c hj₀ he hU⟩, rfl,
    s.cubeShift_isSmallNear_coarse b hme heM hj c hj₀ (hL.trans_eq hSL.symm) he hV⟩

end WilsonLoop

end CoreLean
