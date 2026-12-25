module

public import CoreLean.WilsonLoop.Proof.TailToSum

/-!
# The comparison regions of a group — [WL] `eq:insertion-deviation`, `def:dressed-loop`(ii)

The bound of each insertion of the deviation species of a dressed loop ([WL] `eq:per-insertion`)
refers to a region of the background, its *comparison region*, and the tail clause
(`eq:tail-clause`) sorts the groups by how far that region reaches from a traversal of a later
step.  This file defines these quantities for a group `W` made at a step `j`, whose traversals
have `s = L^j` fine bonds, with the radii `R_t = R₀ (t + 1)` in the units of the scale
(`R₀ = C_box M`):

* `reachIndex`: `t_𝔫(W)`, the least `t ≥ 1` for which the domain `X_W` lies in the ball of
  radius `R_t` about the traversal `𝔫` of the step `j`;
* `comparisonRegion`: the ball of radius `R_{t_𝔫(W)+1}` about `𝔫`;
* `insertionDeviation`: `Dev_𝔫(W; U) = ℓ_W L^{2j} max_p |U(∂p) - 1|` over the plaquettes of the
  comparison region, with `ℓ_W = #_j(X_W)` (`eq:insertion-deviation`);
* `stepReachIndex`: `t^{(k)}_𝔫(W)`, for a traversal `𝔫` of a later step `k` (of `s'` fine
  bonds), the least `t ≥ 1` for which the comparison regions at the traversals of the step `j`
  contained in `𝔫` lie within the distance `R_t` of `𝔫` in the units of the scale `k`;
* `extentRadius`, `extent`: `ext(W)`, the least `R ≥ 0` such that `X_W` and the comparison regions
  at all the traversals of the intervals lie in the ball of radius `R M` about each traversal;
* `Embeds`: the group has one interval, and its comparison regions are boxes of side less than the
  smallest period `N^{(j)}_min` of the torus.

## Main statements

* `InsertionGroup.stepReachIndex_spec`: the comparison regions of `W` at the traversals contained
  in `𝔫` lie within `R_{t^{(k)}_𝔫(W)}` of `𝔫`, when the traversal `𝔫` has sites.
* `InsertionGroup.exists_mem_traversalsAt_div`: a traversal of a later step which meets `W`
  contains a traversal of the step of `W` which meets `W`.

## Implementation notes

* **Units.**  All the sets are sets of fine sites; a radius `R` in the units of a scale whose
  traversals have `s` fine bonds is the fine radius `R s`.  A traversal `𝔪 = (c, m)` of `s` fine
  bonds is contained in the traversal `𝔫 = (c, m')` of `s'` fine bonds if `⌊m s / s'⌋ = m'`
  (`s` divides `s'`).
* **Least numbers** are infima (`sInf`) of sets of natural numbers; the sets are nonempty on the
  torus (`siteNbhd_eq_univ`), which the statements which use the least number assume or prove.
* **The extent** is the real number `ρ / (M s)` for the least fine radius `ρ`: the fine
  `ℓ^∞`-distances are integers, so that the least real radius is attained at a fine radius.

## References

* [WL] `def:dressed-loop`(ii), `eq:insertion-deviation`, `eq:per-insertion`, `eq:tail-clause`.
-/

@[expose] public section

open Finset CoreLean.Blocks

noncomputable section

namespace CoreLean.WilsonLoop

variable {N n : ℕ} [NeZero n]

/-- **The neighbourhood of a nonempty set of radius at least `n / 2` is the torus**: no two sites
are further apart than `n / 2` (`dinf_le_half`). -/
theorem siteNbhd_eq_univ {S : Finset (Site n)} (hS : S.Nonempty) {ρ : ℕ} (hρ : n / 2 ≤ ρ) :
    siteNbhd S ρ = univ := by
  refine eq_univ_of_forall fun x ↦ mem_siteNbhd.2 ?_
  obtain ⟨y, hy⟩ := hS
  exact ⟨y, hy, (dinf_le_half x y).trans hρ⟩

omit [NeZero n] in
/-- A traversal which contains a position of a loop has a site. -/
theorem traversalSites_nonempty {κ : Type*} {γ : κ → List (Bond n)} {s : ℕ} {c : κ}
    (p : Fin (γ c).length) : (traversalSites γ s (c, p.1 / s)).Nonempty :=
  ⟨((γ c).get p).site, mem_biUnion.2 ⟨p, by simp, by simp⟩⟩

namespace InsertionGroup

variable {g : CubeGrid n} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond n)}
  (W : InsertionGroup g γ) (s R₀ : ℕ)

/-- **The reach of a group at a traversal of its step** ([WL] `def:dressed-loop`(ii)):
`t_𝔫(W)`, the least `t ≥ 1` for which the domain `X_W` lies in the ball of radius
`R_t = R₀ (t + 1)` (in the units of the scale, `s` fine bonds) about the traversal `𝔫`. -/
def reachIndex (𝔫 : κ × ℕ) : ℕ :=
  sInf {t | 1 ≤ t ∧ g.unionSites W.domain ⊆ siteNbhd (traversalSites γ s 𝔫) (R₀ * (t + 1) * s)}

/-- **The comparison region of a group at a traversal of its step** ([WL] `def:dressed-loop`(ii)):
the ball `B_∞(𝔫, R_{t_𝔫(W)+1})` about the traversal. -/
def comparisonRegion (𝔫 : κ × ℕ) : Finset (Site n) :=
  siteNbhd (traversalSites γ s 𝔫) (R₀ * (W.reachIndex s R₀ 𝔫 + 2) * s)

variable {G : GaugeGroup N}

/-- **The deviation of the background at a group** ([WL] `eq:insertion-deviation`):
`Dev_𝔫(W; U) = ℓ_W L^{2j} max_p |U(∂p) - 1|`, the maximum over the plaquettes of the comparison
region of `W` at `𝔫`, with the number `ℓ_W = #_j(X_W)` of the cubes of the domain and `L^j = s`. -/
def insertionDeviation (𝔫 : κ × ℕ) (U : GField G n) : ℝ :=
  W.domain.card * (s : ℝ) ^ 2 * maxPlaqDev U (plaquettesMeeting (W.comparisonRegion s R₀ 𝔫))

theorem insertionDeviation_nonneg (𝔫 : κ × ℕ) (U : GField G n) :
    0 ≤ W.insertionDeviation s R₀ 𝔫 U :=
  mul_nonneg (by positivity) (maxPlaqDev_nonneg _ _)

/-- **The reach of a group at a traversal of a later step** ([WL] `def:dressed-loop`(ii)):
`t^{(k)}_𝔫(W)`, the least `t ≥ 1` for which the comparison regions of `W` at the traversals of its
step (of `s` fine bonds) contained in the traversal `𝔫` (of `s'` fine bonds) lie within the
distance `R_t = R₀ (t + 1)` of `𝔫` in the units of the later scale. -/
def stepReachIndex (s' : ℕ) (𝔫 : κ × ℕ) : ℕ :=
  sInf {t | 1 ≤ t ∧ ∀ 𝔪 ∈ W.traversalsAt s, 𝔪.1 = 𝔫.1 → 𝔪.2 * s / s' = 𝔫.2 →
    W.comparisonRegion s R₀ 𝔪 ⊆ siteNbhd (traversalSites γ s' 𝔫) (R₀ * (t + 1) * s')}

/-- **The fine radius of the extent of a group**: the least `ρ` such that the domain `X_W` and the
comparison regions of `W` at all the traversals of its intervals lie in the fine ball of radius
`ρ` about each of these traversals. -/
def extentRadius : ℕ :=
  sInf {ρ | ∀ 𝔫 ∈ W.traversalsAt s, g.unionSites W.domain ∪
    (W.traversalsAt s).biUnion (W.comparisonRegion s R₀) ⊆ siteNbhd (traversalSites γ s 𝔫) ρ}

/-- **The extent of a group** `ext(W)` ([WL] `def:dressed-loop`(ii)): the least `R ≥ 0` such that
`X_W` and the comparison regions of `W` at all the traversals of its intervals lie in the ball of
radius `R M` about each of these traversals, in the units of the scale of `W`. -/
def extent (M : ℕ) : ℝ := W.extentRadius s R₀ / (M * s)

theorem extent_nonneg (M : ℕ) : 0 ≤ W.extent s R₀ M := by
  unfold extent; positivity

/-- **A group embeds in the torus** ([WL] `def:dressed-loop`(ii)): it has one interval, and each
of its comparison regions, a box of side `2 R_{t_𝔫(W)+1} + 1` in the units of its scale, has a
side less than the smallest period `N_min` of the torus in these units. -/
def Embeds (Nmin : ℕ) : Prop :=
  ¬W.IsCross ∧ ∀ 𝔫 ∈ W.traversalsAt s, 2 * (R₀ * (W.reachIndex s R₀ 𝔫 + 2)) + 1 < Nmin

omit [NeZero n] in
/-- **A traversal of a later step which meets a group contains a traversal of the step of the
group which meets it**: for `s ∣ s'`, if `𝔫` (of `s'` fine bonds) meets `W`, a traversal `𝔪` of
`s` fine bonds on the same loop with `⌊𝔪₂ s / s'⌋ = 𝔫₂` meets `W`. -/
theorem exists_mem_traversalsAt_div {s s' : ℕ} (hs : 0 < s) (hss' : s ∣ s') {𝔫 : κ × ℕ}
    (h𝔫 : 𝔫 ∈ W.traversalsAt s') :
    ∃ 𝔪 ∈ W.traversalsAt s, 𝔪.1 = 𝔫.1 ∧ 𝔪.2 * s / s' = 𝔫.2 := by
  obtain ⟨p, hp, rfl⟩ := mem_image.1 h𝔫
  refine ⟨(p.1, p.2 / s), mem_image.2 ⟨p, hp, rfl⟩, rfl, ?_⟩
  obtain ⟨r, rfl⟩ := hss'
  simp only
  rw [← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ hs, Nat.div_div_eq_div_mul]

/-- **The comparison regions lie within the reach at a later step** ([WL] `def:dressed-loop`(ii)):
if the traversal `𝔫` of the later step has nonempty fine sites and `0 < R₀ s'`, then
`t^{(k)}_𝔫(W) ≥ 1` and the comparison regions of `W` at the traversals of its step contained in
`𝔫` lie within the distance `R_{t^{(k)}_𝔫(W)}` of `𝔫`. -/
theorem stepReachIndex_spec {s' : ℕ} {𝔫 : κ × ℕ} (h𝔫 : (traversalSites γ s' 𝔫).Nonempty)
    (hR : 0 < R₀ * s') :
    1 ≤ W.stepReachIndex s R₀ s' 𝔫 ∧ ∀ 𝔪 ∈ W.traversalsAt s, 𝔪.1 = 𝔫.1 → 𝔪.2 * s / s' = 𝔫.2 →
      W.comparisonRegion s R₀ 𝔪 ⊆
        siteNbhd (traversalSites γ s' 𝔫) (R₀ * (W.stepReachIndex s R₀ s' 𝔫 + 1) * s') := by
  refine Nat.sInf_mem (s := {t | 1 ≤ t ∧ ∀ 𝔪 ∈ W.traversalsAt s, 𝔪.1 = 𝔫.1 →
    𝔪.2 * s / s' = 𝔫.2 → W.comparisonRegion s R₀ 𝔪 ⊆
      siteNbhd (traversalSites γ s' 𝔫) (R₀ * (t + 1) * s')}) ⟨n + 1, by omega, fun 𝔪 _ _ _ ↦ ?_⟩
  rw [siteNbhd_eq_univ h𝔫 (by nlinarith [Nat.div_le_self n 2])]
  exact subset_univ _

end InsertionGroup

end CoreLean.WilsonLoop
