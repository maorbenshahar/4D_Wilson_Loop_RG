module

public import CoreLean.WilsonLoop.Core.ComponentFactor
public import CoreLean.WilsonLoop.Core.DeviationActionConstants
public import CoreLean.WilsonLoop.Core.L1Dist
public import CoreLean.WilsonLoop.Core.LargeFieldFactors
public import CoreLean.WilsonLoop.Core.OldTestsReference
public import CoreLean.WilsonLoop.Core.SequenceTruncateSucc
public import CoreLean.WilsonLoop.Core.StepTests
public import CoreLean.WilsonLoop.Core.SummationNumbers

/-!
# The action of a failed deviation test — `lem:deviation-test-action`

At a cube `□'` of a set `𝖰` of a term of a step of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, §14.6) the test of the deviation fails:
`f'_{□'}(V_n) > 2ϑ_n`.  The action of the background gives no factor there by itself, since a
field which differs from the reference field by a gauge transformation of the points of the blocks
has the same action; the action together with the weight of the gauge fixing does
(`lem:deviation-test-action`): on a neighbourhood `N` of `□'` of a radius `r_𝖰`,
`A(χ_N, U) + 𝐆(𝖯_N, V_n) ≥ γ₀ ϑ_n² / (8 N_G)`, for every minimal configuration `U` whose sequence
and data agree with those of the term near the cube.

## Main definitions

* `CoreLean.WilsonLoop.layerAverages`: the averages `M^j(U)` of a field on all the layers, as data.
* `CoreLean.WilsonLoop.DomainSeq.deviationNbhd`: the set `N`, the union of the cells `Δ(y)` of
  the points `y` of the layers `j ≤ n` of a sequence whose weighted distance from the first ends of
  a set of bonds is less than a radius.
* `CoreLean.WilsonLoop.HistoryTests.DeviationTestSetting`: the setting of the lemma: a term of a
  step at a cube of its set `𝖰` where the test of the deviation fails, and a configuration `U` of
  the lemma.
* `CoreLean.WilsonLoop.HistoryTests.IsDeviationSeq`: the sequence `𝒮` of the proof, with the
  domain `𝒪` in the place of the index `n + 1`.

## Main statements

* `CoreLean.WilsonLoop.HistoryTests.exists_mul_sq_le_regionAction_add_gaugeFixingFunction`:
  `lem:deviation-test-action`.
* The named steps of its proof: `DeviationTestSetting.exists_isDeviationSeq` (the place of `𝒪` and
  the sequence of the cube), `DeviationTestSetting.blockBounds` and
  `exists_bondsDeviation_le` (the coordinates, from `lem:block-bond-comparison`, with
  `exists_norm_bondLog_le`),
  `DeviationTestSetting.sq_vartheta_div_lt` (the size of `B̃`), `exists_mul_deviationSq_le`
  (`eq:deviation-lower`), `exists_abs_regionAction_compl_sub_le` (the plaquettes outside `N`),
  `DeviationTestSetting.cubeGaugePoints_subset` (`𝖯_𝒪 ⊂ 𝖯_N`).
* The place of `𝒪`: `deviationDomain_subset_unionSites_enlarge` (in the cubes of `𝗋_{n+1}` touching
  that of `□'`), `deviationDomain_subset_deviationHull` (`𝒪 ⊆ H`), `deviationDomain_subset_D₂`,
  `disjoint_deviationDomain_newΩ` (`𝒪 ⊆ D₂ \ Ω_{n+1}`).
* `DomainSeq.exists_d1_le_of_mem_deviationNbhd`: the neighbourhood `N` lies within the
  `ℓ¹`-distance `(ρ + 3) a_n` of `𝒪`.

## Implementation notes

* **The term.**  What the proof uses of the term is: its label `ℓ` of the order `n`, the pair
  `(𝖯, 𝖰)` of its weight with the new domain `Ω_{n+1} = newΩ 𝖯 𝖰` (`def:step-weights`(i)), the
  cube `□' ∈ 𝖰 ⊆ D₃`, the failed test `f'_{□'}(V_n) > 2ϑ_n` (the factor
  `1 - χ̄(f'_{□'}/(2ϑ_n))` does not vanish), the factor `χ̄(f_{□'}(V_{n+1})/ε_{n+1})` of the
  plaquette test of `□'` (`□' ⊂ D₁`, `□' ∉ 𝖯`), which does not vanish, so that `f_{□'}(V_{n+1})` is
  finite and the cube minimiser of `□'` is defined, and the factor `χ_Ax(𝖯¹ \ Ω_{n+1}, V_n)` of the
  weight of the gauge fixing, which does not vanish.  `DeviationTestSetting` lists these.
* **The numbers.**  `thm:minimiser` holds at the numbers `K`, with which the tests are formed
  (`MinimiserSetting`, as in `lem:plaquette-test-action`): the proof uses it for the plaquettes
  of `U` and of `Ũ`.  The steps up to the coordinates (`blockBounds`, `sq_vartheta_div_lt`) take
  the explicit conditions of `eq:deviation-a-star` (`DeviationExplicitConstants`), by which the
  data of `𝒮` are regular and `Ũ` exists.
* **The configuration `U`** is a minimal configuration in the axial gauge of the rule of the tests,
  on the torus, of a sequence `Σ` with the block size `M` and the separation `27` of the labels,
  for data regular with the constant `2a_⋆`, whose domains `Σ_j`, `j ≤ n`, contain the set `H` of
  the points within `2 M R_{n+1} a_{n+1}` of `□'`, whose domains `Σ_j`, `j > n`, do not meet `H`,
  and whose data on the bonds of `T^{(n)}` in `H` are `V_n`.
* **The conditions on `γ`.**  The Core asks `γ` so small that "the conditions named in the proof
  hold at the order `n`".  They are fields of `DeviationTestSetting`: the bound
  `4 K₃ C_c C_s B₃ ε'' e^{-½ δ₂ M₂ R_{n+1}} ≤ ϑ_n` of `eq:deviation-cube` and
  `4 ε_n ≤ 100 L² B₃ ε''` of the coordinates; the others belong to the named steps.  So is
  `R_{n+1} ≥ 8` of "The place of `𝒪`", which makes `Σ_1 ⊃ ⋯ ⊃ Σ_n ⊃ 𝒪` separated: the Core draws
  it from `R ≥ 50` at the steps and `def:admissible`(iii), and it is kept as a hypothesis on the
  cube system, as `R_j ≥ 7` in `lem:plaquette-test-action`.  The block-size condition
  `27 M ≥ r₁(½, δ₂)` of `eq:summation`, part of the Core's standing `M ≥ M_*` (`def:block-size`),
  is a field too.
* **The block size.**  The thresholds of `eq:deviation-a-star` (`b_lower`, so `a_𝖰`) depend on the
  block size `M` (`C_V ∝ M⁸`, and `M ε₁ ≤ a₉` of `thm:unit-lattice`): the statements fix
  `M = L^{eM}` before choosing them.  `γ₀` and `C₄` depend on `L` and `G` only.
* **The weighted distance of `N`** is that of the sequence `Σ_1 ⊃ ⋯ ⊃ Σ_n` (`DomainSeq.truncate`),
  whose spacings are at most `a_n`, as in the Core.
* **`γ₀`** is the number of `thm:unit-lattice`(i), which is not formalised: the statement asserts a
  number `γ₀ > 0` chosen before the numbers of the minimiser, the constant `a_⋆`, the order and the
  configuration, as in the Core ("depend on `L` and `G` only").  So does
  `exists_mul_deviationSq_le`.
* **The coordinates** `B̃(b) = (1/i) log(V_n(b) V^{(n)}(b)⁻¹)` are the series `bondLog`, which is
  `0` where it diverges, so that a bound on `‖B̃(b)‖` does not make `B̃(b)` a logarithm.  The
  steps after the coordinates take the closeness `‖V_n(b) V^{(n)}(b)⁻¹ - id‖ ≤ b_⋆/2 < 1` on
  `𝖻(𝒪)` (`exists_bondsDeviation_le`), below the radius of convergence, from which
  `‖B̃(b)‖ ≤ b_⋆` follows (`norm_bondLog_le_of_bondDeviation_le`).
* **The domain `𝒪` in the place of `Ω_{n+1}`.**  The proof applies `lem:localised-background`
  and `lem:old-tests`(ii) to the sequence `𝒮` whose domain of the index `n + 1` is `𝒪`, not the
  `Ω_{n+1}` of the term.  The Lean form of `lem:old-tests`(ii), `bondDeviation_cubeMinimiser_le`,
  is stated for a general sequence of domains with its own domain of the index `n + 1`, so it
  applies to `𝒮` directly; results stated only at the `Ω_{n+1}` of a label should get their
  general form here, and the `Ω_{n+1}` versions become specialisations of it.
* **`N_G`** is `N`.  `A(χ_N, U)` is the action of the plaquettes based in `N` (`regionAction` with
  the weight `1`), `tr B̃(b)²` the normalised trace `ntr`.

## References

* Core, `lem:deviation-test-action` and its proof, `eq:deviation-a-star`, `eq:deviation-radius`,
  `lem:block-bond-comparison`, `def:step-weights`(i), `def:step-setting`(ii), (iii),
  `thm:unit-lattice`(i), `lem:localised-background`, `lem:old-tests`(iii).
-/

@[expose] public section

open Finset

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Cubes CubeGrid

namespace CubeGrid

-- The home of this lemma is next to `CubeGrid.IsUnion.meeting_eq_inner`
-- (`Core/EnlargeSites.lean`); it is here to spare the many dependents of that file a rebuild.
variable {n : ℕ} [NeZero n] {g : CubeGrid n} in
/-- **The cubes which meet a subset of a union `X` of cubes lie in `X`.** -/
theorem IsUnion.unionSites_meeting_subset {X S : Finset (Site n)} (hX : g.IsUnion X)
    (hS : S ⊆ X) : g.unionSites (g.meeting S) ⊆ X := fun x hx ↦ by
  obtain ⟨z, hz, hzx⟩ := mem_meeting_iff_exists_cubeOf_eq.1 (mem_unionSites.1 hx)
  exact hX z (hS hz) (mem_sites.2 hzx.symm)

end CubeGrid

-- The home of this lemma is next to `Blocks.dinf_le_iff` (`Core/LinfDist.lean`); it is here to
-- spare the many dependents of that file a rebuild.
/-- **A site within `h + l` of a site `y` is within `l` of a site within `h` of `y`**: in each
direction the displacement splits (`exists_cd_split`). -/
theorem exists_dinf_le_of_dinf_le_add {n : ℕ} [NeZero n] {x y : Site n} {h l : ℕ}
    (hxy : Blocks.dinf x y ≤ h + l) : ∃ z, Blocks.dinf z y ≤ h ∧ Blocks.dinf x z ≤ l := by
  choose w hw hw' using fun μ ↦ exists_cd_split (Blocks.dinf_le_iff.1 hxy μ)
  refine ⟨y + w, Blocks.dinf_le_iff.2 fun μ ↦ ?_, Blocks.dinf_le_iff.2 fun μ ↦ ?_⟩
  · simpa using hw μ
  · simpa [sub_add_eq_sub_sub] using hw' μ

/-! ### The averages of a field on all the layers, and the neighbourhood `N` -/

/-- **The averages `M^j(U)` of a field on all the layers** (Core, the proof of
`lem:deviation-test-action`: "let the data of `𝒮` be the averages of `U` on its layers"), as data;
the layers `j > k` carry the field `1`. -/
def layerAverages {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (S : Scales)
    (hr : G.IsLogRadius r) (U : GField G S.size) : Data G S :=
  fun j ↦ if hj : j ≤ S.k then fieldAverage S hr j hj U else 1

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)

open Classical in
/-- **The neighbourhood `N`** (Core, `lem:deviation-test-action`): the union of the cells `Δ(y)` of
the points `y` of the layers of the sequence `Σ_1 ⊃ ⋯ ⊃ Σ_n` (the points of `T^{(j)}` in
`Σ_j \ Σ_{j+1}` for `j < n`, in `Σ_n` for `j = n`) whose weighted distance from the first end of
a bond of `B` is less than `ρ`.  The weighted distance is that of the sequence `Σ_1 ⊃ ⋯ ⊃ Σ_n`
(`D.truncate n`), whose spacings are at most `a_n`, not that of `Σ`, whose domains `Σ_j`, `j > n`,
would shorten the paths through them. -/
def deviationNbhd (n : ℕ) (hn : n ≤ S.k) (B : Finset (Fin 4 × Site (S.cellNum n))) (ρ : ℝ) :
    Finset (Site S.size) :=
  univ.filter fun x ↦ ∃ j, ∃ hj : j ≤ n,
    (S.cells j (hj.trans hn)).centre ((S.cells j (hj.trans hn)).cubeOf x) ∈ D.Ω j ∧
    (j < n → (S.cells j (hj.trans hn)).centre ((S.cells j (hj.trans hn)).cubeOf x) ∉ D.Ω (j + 1)) ∧
    ∃ b ∈ B, (D.truncate n).siteDist
      ((S.cells j (hj.trans hn)).centre ((S.cells j (hj.trans hn)).cubeOf x))
      ((S.cells n hn).centre b.2) < ρ

/-- **`N` lies near the bonds** (Core, `lem:deviation-test-action`: `N` lies within the
`ℓ¹`-distance `(r_𝖰 + 4) a_n` of `𝒪`): a point of the neighbourhood of the radius `ρ` of the bonds
of `T^{(n)}` meeting a set `Λ` lies within the `ℓ¹`-distance `(ρ + 3) a_n` of `Λ`.  A point
`x ∈ N` lies within `2 a_n` of the centre `p` of its cell of a layer `j ≤ n`; `p` lies within the
weighted distance `ρ`, so the `ℓ¹`-distance `ρ a_n`, of the first end `q` of a bond meeting `Λ`
(`d1_div_pow_le_siteDist`, the domains of `Σ_1 ⊃ ⋯ ⊃ Σ_n` above `n` being empty); and `q` lies
within `a_n` of an end of that bond in `Λ`.  The Core's `+ 4` has one `a_n` to spare. -/
theorem exists_d1_le_of_mem_deviationNbhd {n : ℕ} {hn : n ≤ S.k} {Λ : Finset (Site S.size)}
    {ρ : ℝ} {x : Site S.size} (hx : x ∈ D.deviationNbhd n hn (S.bondsMeeting n hn Λ) ρ) :
    ∃ y ∈ Λ, (Blocks.d1 x y : ℝ) ≤ (ρ + 3) * S.L ^ n := by
  obtain ⟨j, hj, -, -, b, hb, hd⟩ := (mem_filter.1 hx).2
  -- `|x - p|₁ ≤ 2 a_n`
  have hxp := (S.cells j (hj.trans hn)).d1_centre_cubeOf_le x
  rw [Scales.cells_side] at hxp
  have hjn : S.L ^ j ≤ S.L ^ n := Nat.pow_le_pow_right S.L_pos hj
  -- an end `y ∈ Λ` of the bond, `|q - y|₁ ≤ a_n`
  obtain ⟨y, hy, hqy⟩ : ∃ y ∈ Λ, Blocks.d1 ((S.cells n hn).centre b.2) y ≤ S.L ^ n := by
    rcases Scales.mem_bondsMeeting.1 hb with h | h
    · exact ⟨_, h, by simp [Transports.d1_self]⟩
    · exact ⟨_, h, (S.cells n hn).d1_centre_add_unit_le b.2 b.1⟩
  generalize (S.cells j (hj.trans hn)).centre ((S.cells j (hj.trans hn)).cubeOf x) = p at hd hxp
  generalize (S.cells n hn).centre b.2 = q at hd hqy
  -- `|p - q|₁ < ρ a_n`
  have hL : (0 : ℝ) < (S.L : ℝ) ^ n := by have := S.L_pos; positivity
  have hpq := (D.truncate n).d1_div_pow_le_siteDist (truncate_Ω_of_lt (lt_add_one n)) p q
  rw [div_le_iff₀ hL] at hpq
  refine ⟨y, hy, ?_⟩
  have h₁ := Transports.d1_triangle x p y
  have h₂ := Transports.d1_triangle p q y
  have h₃ : (Blocks.d1 x y : ℝ) ≤ 2 * S.L ^ n + Blocks.d1 p q + S.L ^ n := by
    exact_mod_cast (by omega)
  have h₄ : (D.truncate n).siteDist p q * (S.L : ℝ) ^ n < ρ * S.L ^ n :=
    mul_lt_mul_of_pos_right hd hL
  linarith

end DomainSeq

open Classical in
/-- The positive plaquettes based in a set `X` of sites: `A(χ_X, U)` is the action of these
(`regionAction` with the weight `1`). -/
def plaquettesBasedIn {n : ℕ} [NeZero n] (X : Finset (Site n)) : Finset (Site n × Fin 4 × Fin 4) :=
  (plaquettesIn univ).filter fun p ↦ p.1 ∈ X

/-- The plaquettes based in `X` and those based outside `X` make up all the positive plaquettes, so
that `A(U) = A(χ_X, U) + A(1 - χ_X, U)`. -/
theorem regionAction_plaquettesBasedIn_add_compl {n : ℕ} [NeZero n] (X : Finset (Site n))
    (w : Site n → ℝ) (U : Config N n) :
    regionAction w (plaquettesBasedIn X) U + regionAction w (plaquettesBasedIn Xᶜ) U =
      regionAction w (plaquettesIn univ) U := by
  classical
  have hX : plaquettesBasedIn Xᶜ = (plaquettesIn univ).filter fun p ↦ ¬ p.1 ∈ X := by
    simp only [plaquettesBasedIn, mem_compl]
  rw [← regionAction_union, plaquettesBasedIn, hX, filter_union_filter_not_eq]
  rw [plaquettesBasedIn, hX]
  exact disjoint_filter.2 fun _ _ h h' ↦ h' h

/-! ### The setting of the lemma -/

namespace TransportRule

variable {G : GaugeGroup N} {S : Scales} (𝔱 : TransportRule G S) (n : ℕ) (hn : n + 1 ≤ S.k)

-- The home of this lemma is next to `TransportRule.gaugeFixingFunction_nonneg`
-- (`Core/StepWeights.lean`); it is here to spare the many dependents of that file a rebuild.
/-- **`𝐆(𝖯, V_n)` is monotone in `𝖯`**: its terms are nonnegative. -/
theorem gaugeFixingFunction_mono {P P' : Finset (S.cells (n + 1) hn).Idx} (h : P ⊆ P')
    (V : GField G (S.cellNum n)) :
    𝔱.gaugeFixingFunction n hn P V ≤ 𝔱.gaugeFixingFunction n hn P' V :=
  sum_le_sum_of_subset_of_nonneg (S.offCentrePoints_mono h) fun _ _ _ ↦
    sub_nonneg.2 (GaugeGroup.re_ntr_le_one _)

end TransportRule

namespace HistoryTests

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {C : CubeSystem} (H : HistoryTests C G) {n : ℕ} (ℓ : Label C n) (hk : n < C.k)

/-- **The domain `𝒪`** (Core, `lem:deviation-test-action`): the union of the cubes of `π_{n+1}`
which meet `□'^{∼4}`. -/
def deviationDomain (c : (C.s (n + 1) hk).Idx) : Finset (Site C.size) :=
  (C.pi (n + 1) hk).unionSites ((C.pi (n + 1) hk).meeting (cubeSupport C (n + 1) hk c 4))

/-- **The set `H`** (Core, `lem:deviation-test-action`): the points within the `ℓ^∞`-distance
`2 M R_{n+1} a_{n+1}` of `□'`. -/
def deviationHull (c : (C.s (n + 1) hk).Idx) : Finset (Site C.size) :=
  siteNbhd ((C.s (n + 1) hk).unionSites {c}) (2 * C.M * C.R (n + 1) * C.L ^ (n + 1))

/-! ### The place of `𝒪` -/

/-- **`𝒪` lies in the cubes of `𝗋_{n+1}` touching the cube of `□'`** (Core, the proof of
`lem:deviation-test-action`, "The place of `𝒪`"): `□'^{∼4}` lies there, by
`(L + 4) M₂ ≤ L² M₂ ≤ M` (`cubeSupport_subset_unionSites_enlarge`), and these cubes form a union of
cubes of `π_{n+1}`. -/
theorem deviationDomain_subset_unionSites_enlarge (c : (C.s (n + 1) hk).Idx) :
    deviationDomain hk c ⊆
      (C.r (n + 1) hk).unionSites (enlarge {parent (C.s (n + 1) hk) (C.r (n + 1) hk) c}) :=
  ((isUnion_unionSites _).of_dvd (C.pi_side_dvd_r hk)).unionSites_meeting_subset
    (cubeSupport_subset_unionSites_enlarge C (n + 1) hk c (by nlinarith [C.three_le_L]))

/-- **`𝒪` lies in `H`** (Core, the proof of `lem:deviation-test-action`, "The place of `𝒪`"): its
points lie in the cubes of `𝗋_{n+1}` touching the cube `P` of `□'`, within
`(r - 1)/2 + r` of the centre of `P`, which is within `(r - 1)/2` of the centre of `□'`; so they
are within `2 M R_{n+1} a_{n+1}` of `□'`. -/
theorem deviationDomain_subset_deviationHull (c : (C.s (n + 1) hk).Idx) :
    deviationDomain hk c ⊆ deviationHull hk c := by
  set P := parent (C.s (n + 1) hk) (C.r (n + 1) hk) c
  intro x hx
  obtain ⟨Q, hQ, hPQ⟩ := mem_enlarge.1 (mem_unionSites.1
    (deviationDomain_subset_unionSites_enlarge hk c hx))
  rw [mem_singleton.1 hQ] at hPQ
  have h₁ : Blocks.dinf x ((C.r (n + 1) hk).centre P) ≤
      ((C.r (n + 1) hk).side - 1) / 2 + (C.r (n + 1) hk).side * 1 :=
    near_cubeOf_iff_dinf_centre_le.1 hPQ.symm
  have h₂ : Blocks.dinf ((C.s (n + 1) hk).centre c) ((C.r (n + 1) hk).centre P) ≤
      ((C.r (n + 1) hk).side - 1) / 2 + (C.r (n + 1) hk).side * 0 :=
    near_cubeOf_iff_dinf_centre_le.1 (by
      rw [mem_sites.1 (centre_mem_sites_parent (C.s_side_dvd_r hk) c)]; exact near_refl _ _)
  refine mem_siteNbhd.2 ⟨_, mem_unionSites.2 (by rw [cubeOf_centre]; exact mem_singleton_self c),
    ?_⟩
  have h₃ := Blocks.dinf_triangle x ((C.r (n + 1) hk).centre P) ((C.s (n + 1) hk).centre c)
  rw [Blocks.dinf_comm ((C.r (n + 1) hk).centre P)] at h₃
  have hr : 2 * C.M * C.R (n + 1) * C.L ^ (n + 1) = 2 * (C.r (n + 1) hk).side := by
    rw [C.r_side hk, mul_assoc 2, mul_assoc 2]
  omega

/-- **The points of `𝒪` lie within `4 M₂ R_{n+1} a_{n+1} + M a_{n+1}` of `□'`** (Core, the proof
of `lem:deviation-test-action`, "The place of `𝒪`"): a point of `𝒪` shares its cube of `π_{n+1}`
with a point of `□'^{∼4}`, which lies within `4 M₂ R_{n+1} a_{n+1}` of `□'`. -/
theorem exists_dinf_le_of_mem_deviationDomain (c : (C.s (n + 1) hk).Idx) {x : Site C.size}
    (hx : x ∈ deviationDomain hk c) :
    ∃ z ∈ (C.s (n + 1) hk).sites c,
      Blocks.dinf x z ≤ 4 * (C.m (n + 1) hk).side + (C.pi (n + 1) hk).side := by
  obtain ⟨w, hw, hwx⟩ := mem_meeting_iff_exists_cubeOf_eq.1 (mem_unionSites.1 hx)
  -- `x` and `w` lie in one cube of `π_{n+1}`
  have hx' : Blocks.dinf x ((C.pi (n + 1) hk).centre ((C.pi (n + 1) hk).cubeOf x)) ≤
      ((C.pi (n + 1) hk).side - 1) / 2 + (C.pi (n + 1) hk).side * 0 :=
    near_cubeOf_iff_dinf_centre_le.1 (near_refl _ _)
  have hw' : Blocks.dinf w ((C.pi (n + 1) hk).centre ((C.pi (n + 1) hk).cubeOf x)) ≤
      ((C.pi (n + 1) hk).side - 1) / 2 + (C.pi (n + 1) hk).side * 0 :=
    near_cubeOf_iff_dinf_centre_le.1 (by rw [hwx]; exact near_refl _ _)
  have h₁ := Blocks.dinf_triangle x ((C.pi (n + 1) hk).centre ((C.pi (n + 1) hk).cubeOf x)) w
  have hcw := Blocks.dinf_comm ((C.pi (n + 1) hk).centre ((C.pi (n + 1) hk).cubeOf x)) w
  -- `w` lies within `4 m` of a point `z` of `□'`
  obtain ⟨z, hz, hwz⟩ := exists_dinf_le_of_dinf_le_add (CubeSystem.mem_cubeSupport_iff.1 hw)
  refine ⟨z, mem_sites.2 (near_zero.1 (near_cubeOf_iff_dinf_centre_le.2 (by omega))), ?_⟩
  have h₂ := Blocks.dinf_triangle x w z
  have : ((C.pi (n + 1) hk).side - 1) / 2 + ((C.pi (n + 1) hk).side - 1) / 2 ≤
      (C.pi (n + 1) hk).side := by omega
  omega

/-- **`Σ_n ⊃ 𝒪` is separated** (Core, the proof of `lem:deviation-test-action`, "The sequence of the
cube"): for `R_{n+1} ≥ 8` and a set `X ⊇ H`, `dist(Xᶜ, 𝒪) > 27 M a_n`.  A point outside `H` is
farther than `2 M R_{n+1} a_{n+1}` from `□'`, and a point of `𝒪` within
`4 M₂ R_{n+1} a_{n+1} + M a_{n+1}` of it; `(2 R - 4 R/9 - 1) L > 27` for `M ≥ L² M₂ ≥ 9 M₂`,
`R ≥ 8` and `L ≥ 3`. -/
theorem distGE_compl_deviationDomain (c : (C.s (n + 1) hk).Idx) {X : Finset (Site C.size)}
    (hX : deviationHull hk c ⊆ X) (hR : 8 ≤ C.R (n + 1)) :
    DistGE (27 * C.L ^ C.eM * C.L ^ n + 1) Xᶜ (deviationDomain hk c) := by
  intro x hx y hy
  obtain ⟨z, hz, hyz⟩ := exists_dinf_le_of_mem_deviationDomain hk c hy
  have hxz : ¬ Blocks.dinf x z ≤ 2 * C.M * C.R (n + 1) * C.L ^ (n + 1) := fun h ↦
    mem_compl.1 hx (hX (mem_siteNbhd.2 ⟨z, mem_unionSites.2 (mem_singleton.2 (mem_sites.1 hz)),
      h⟩))
  have h₁ := Blocks.dinf_triangle x y z
  -- the arithmetic of the sides
  have hL := C.three_le_L
  have hM : C.L ^ 2 * C.M₂ ≤ C.M := by
    rw [CubeSystem.M, CubeSystem.M₂, ← pow_add]
    exact Nat.pow_le_pow_right C.L_pos (by have := C.eM₂_add_two_le; omega)
  have h9 : 9 * (C.M₂ * C.R (n + 1) * C.L ^ (n + 1)) ≤ C.M * C.R (n + 1) * C.L ^ (n + 1) := by
    have : 9 * C.M₂ ≤ C.M := le_trans (Nat.mul_le_mul_right _ (by nlinarith)) hM
    calc 9 * (C.M₂ * C.R (n + 1) * C.L ^ (n + 1)) = 9 * C.M₂ * (C.R (n + 1) * C.L ^ (n + 1)) := by
          ring
      _ ≤ C.M * (C.R (n + 1) * C.L ^ (n + 1)) := Nat.mul_le_mul_right _ this
      _ = C.M * C.R (n + 1) * C.L ^ (n + 1) := by ring
  have h8 : 8 * (C.M * C.L ^ (n + 1)) ≤ C.M * C.R (n + 1) * C.L ^ (n + 1) := by
    calc 8 * (C.M * C.L ^ (n + 1)) ≤ C.R (n + 1) * (C.M * C.L ^ (n + 1)) :=
          Nat.mul_le_mul_right _ hR
      _ = C.M * C.R (n + 1) * C.L ^ (n + 1) := by ring
  have h3 : 3 * (C.L ^ C.eM * C.L ^ n) ≤ C.M * C.L ^ (n + 1) := by
    calc 3 * (C.L ^ C.eM * C.L ^ n) ≤ C.L * (C.L ^ C.eM * C.L ^ n) := Nat.mul_le_mul_right _ hL
      _ = C.M * C.L ^ (n + 1) := by rw [CubeSystem.M, pow_succ]; ring
  have h1 : 1 ≤ C.M * C.L ^ (n + 1) := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (pow_ne_zero _ C.L_pos.ne') (pow_ne_zero _ C.L_pos.ne'))
  have hm : (C.m (n + 1) hk).side = C.M₂ * C.R (n + 1) * C.L ^ (n + 1) := C.m_side hk
  have hp : (C.pi (n + 1) hk).side = C.M * C.L ^ (n + 1) := C.pi_side hk
  have h2 : 2 * C.M * C.R (n + 1) * C.L ^ (n + 1) = 2 * (C.M * C.R (n + 1) * C.L ^ (n + 1)) := by
    ring
  have h27 : 27 * C.L ^ C.eM * C.L ^ n = 27 * (C.L ^ C.eM * C.L ^ n) := by ring
  omega

variable {ℓ hk}

/-- **`𝒪` lies in `D₂`** (Core, the proof of `lem:deviation-test-action`, "The place of `𝒪`"): for a
cube `□'` of `𝗌_{n+1}` in `D₃ = D₂^{∼-1}`, the cubes of `𝗋_{n+1}` touching the cube of `□'` lie in
`D₂`. -/
theorem deviationDomain_subset_D₂ {P : Finset (C.s (n + 1) hk).Idx} {c : (C.s (n + 1) hk).Idx}
    (hc : c ∈ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P)) :
    deviationDomain hk c ⊆ (C.r (n + 1) hk).unionSites (ℓ.D₂ hk P) :=
  (deviationDomain_subset_unionSites_enlarge hk c).trans <| unionSites_mono <| by
    rw [← enlargeIter_one, enlargeIter_subset_iff, singleton_subset_iff]
    exact mem_refine.1 hc

/-- **`𝒪` does not meet `Ω_{n+1}`** (Core, the proof of `lem:deviation-test-action`, "The place of
`𝒪`"): for a cube `□'` of `𝖰`, the cubes of `𝗋_{n+1}` touching the cube of `□'` lie in `𝖰'^{∼2}`,
which `Ω_{n+1}` does not meet (`eq:new-omega`). -/
theorem disjoint_deviationDomain_newΩ {P Q' : Finset (C.s (n + 1) hk).Idx}
    {c : (C.s (n + 1) hk).Idx} (hc : c ∈ Q') :
    Disjoint (deviationDomain hk c) ((C.r (n + 1) hk).unionSites (ℓ.newΩ hk P Q')) := by
  refine disjoint_left.2 fun x hx hxΩ ↦ ?_
  have h := mem_unionSites.1 (deviationDomain_subset_unionSites_enlarge hk c hx)
  rw [mem_unionSites, Label.newΩ, mem_compl] at hxΩ
  refine hxΩ (mem_union_left _ (enlargeIter_mono_left (by norm_num : 1 ≤ 2) _
    (enlargeIter_mono (singleton_subset_iff.2 ?_) 1 h)))
  exact cover_subset_meet _ (mem_cover.2 ⟨c, hc, rfl⟩)

variable (ℓ hk)

open Classical in
/-- **The points `𝖯_𝒪` of `T^{(n+1)}` in `𝒪`**, the layer `Γ_{n+1}` of the sequence `𝒮` of the
proof of `lem:deviation-test-action`. -/
def cubeGaugePoints (c : (C.s (n + 1) hk).Idx) : Finset (C.cells (n + 1) hk).Idx :=
  univ.filter fun y ↦ (C.cells (n + 1) hk).centre y ∈ deviationDomain hk c

open Classical in
/-- **The points `𝖯_X` of `𝖯¹ \ Ω_{n+1}` in a set `X`** (Core, `lem:deviation-test-action`: "`𝖯_N`
the set of the points of `𝖯¹ \ Ω_{n+1}` in `N`"), for the pair `(𝖯, 𝖰)` of the weight of a term
with the new domain `Ω_{n+1} = newΩ 𝖯 𝖰`. -/
def gaugePointsIn (P Q' : Finset (C.s (n + 1) hk).Idx) (X : Finset (Site C.size)) :
    Finset (C.cells (n + 1) hk).Idx :=
  (ℓ.gaugePointsOff hk P (ℓ.newΩ hk P Q')).filter fun y ↦ (C.cells (n + 1) hk).centre y ∈ X

variable (hr : G.IsLogRadius r) (hG : G.LieInput) (K : MinimiserConstants G r L)
  (𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27)

/-- **The configuration `Ũ`** of the proof of `lem:deviation-test-action` (Core): the minimal
configuration in the axial gauge of the rule of the tests, on the torus, of the sequence `𝒮` for
the averages of `U` on the layers. -/
def deviationBackground (U : GField G C.size) : GField G C.size :=
  stepBackgroundField hr 𝒮 univ hG H.𝔱 K.a₀v K.a₁v (layerAverages C.toScales hr U)

/-- **The field `V^{(n)} = M^n(Ũ)`** of the proof of `lem:deviation-test-action` (Core). -/
def deviationField (U : GField G C.size) : GField G (C.cellNum n) :=
  evaluationField hr 𝒮 univ hG H.𝔱 K.a₀v K.a₁v n hk (layerAverages C.toScales hr U)

omit [NeZero N] [CompactSpace G.carrier] in
variable {hk} in
/-- **`β̃² = Σ_{b ∈ 𝖻^*(𝒪)} tr B̃(b)²`** (Core, `eq:deviation-size`), with
`B̃(b) = (1/i) log(V_n(b) V^{(n)}(b)⁻¹)` (`eq:deviation-coordinates`, `bondLog`) and the
normalised trace. -/
def deviationSq (c : (C.s (n + 1) hk).Idx) (Vn W : GField G (C.cellNum n)) : ℝ :=
  ∑ b ∈ C.stepStarBonds n hk (deviationDomain hk c), (ntr (bondLog Vn W b * bondLog Vn W b)).re

variable {hk} in
/-- **The setting of `lem:deviation-test-action`** (Core): a term of a step of the order `n` with
the label `ℓ` and the pair `(𝖯, 𝖰)` of its weight, at the field `V_n` of the layer `n`; a cube `□'`
of `𝖰` at which the deviation test fails, `f'_{□'}(V_n) > 2ϑ_n`, the factor `χ_Ax` of the gauge
fixing of `𝖯¹ \ Ω_{n+1}` and the plaquette test of `□'` not vanishing; and a configuration
`U = U'` continued by the datum `V'_0`, minimal in the axial gauge of the rule of the tests on the
torus for a sequence `Σ` with the block size and the separation of the labels and data `V'` regular
with the constant `2a`, whose domains contain `H` up to the index `n` and do not meet it above,
with the data `V_n` on the bonds of `T^{(n)}` in `H`.  The numbers are those `K` of
`thm:minimiser`, which holds at them, and with which the tests are formed (`MinimiserSetting`), and
`Q` of `lem:localised-background`.  The last four fields are conditions on the parameters which the
proof names: `R_{n+1} ≥ 8`, the block-size condition `27 M ≥ r₁(½, δ₂)` of `eq:summation`, and the
two conditions on `γ`. -/
structure DeviationTestSetting (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (eMc : ℕ) (Q : LocalisedBackgroundConstants) (a : ℝ)
    (P Q' : Finset (C.s (n + 1) hk).Idx) (c : (C.s (n + 1) hk).Idx) (Vn : GField G (C.cellNum n))
    (D : DomainSeq C.toScales C.eM C.eM_le_mT 27) (V' : Data G C.toScales)
    (U' : SupportField G (univ : Finset (Site C.size))) : Prop where
  /-- `thm:minimiser` holds at the numbers `K`, with which the tests are formed, and
  `R₂ M₁ ≤ M_c ≤ M₂` (`def:parameters`, `eq:layer-condition`). -/
  minimiserSetting : H.MinimiserSetting K hr hG eMc
  /-- `Q` are numbers of `lem:localised-background` for `K`. -/
  isLocalisedBackgroundConstants : K.IsLocalisedBackgroundConstants hr hG eMc Q
  /-- The rule of the tests is one of the Core's rules `ax`, `m` (`def:transports`). -/
  𝔱_eq : H.𝔱 = TransportRule.ax G C.toScales ∨ H.𝔱 = TransportRule.mean C.toScales hr hG
  /-- `𝖰 ⊆ D₃` (`def:step-weights`(i)). -/
  subset_D₃ : Q' ⊆ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P)
  /-- `□' ∈ 𝖰`. -/
  mem : c ∈ Q'
  /-- The deviation test fails at `□'`: `f'_{□'}(V_n) > 2ϑ_n`. -/
  deviation_gt : 2 * H.ϑ n < H.deviation n hk c Vn
  /-- The plaquette test of `□'` is finite, `f_{□'}(V_{n+1}) < ∞`, `V_{n+1} = M(V_n)`: its factor
  `χ̄(f_{□'}(V_{n+1})/ε_{n+1})` is a factor of the term (`□' ⊂ D₁`, `□' ∉ 𝖯`) and does not vanish,
  so that the cube minimiser of `□'` is defined (Core, the proof, "The place of `𝒪`"). -/
  test_ne_top : H.cubeTest.test (n + 1) hk c (stepAverage C.toScales H.cubeTest.hr n hk Vn) ≠ ⊤
  /-- The factor `χ_Ax(𝖯¹ \ Ω_{n+1}, V_n)` of the weight of the gauge fixing does not vanish. -/
  axialCutoff_ne_zero :
    H.𝔱.axialCutoff n hk (H.ε n).toReal (ℓ.gaugePointsOff hk P (ℓ.newΩ hk P Q')) Vn ≠ 0
  /-- The sequence `Σ` fits the numbers of `thm:minimiser`. -/
  fits : K.Fits D
  /-- The data `V'` of `Σ` are regular with the constant `2a`. -/
  isRegularData : IsRegularData hr D univ V' (2 * a)
  /-- `U` is a minimal configuration of `Σ` for `V'`, on the torus. -/
  isMinimal : IsMinimal hr D univ hG K.a₀v V' U'
  /-- `U` is in the axial gauge of the rule of the tests. -/
  isAxialGaugeOn : D.IsAxialGaugeOn univ H.𝔱 hr V' U'
  /-- The domains `Σ_j`, `j ≤ n`, contain `H`. -/
  hull_subset : ∀ j ≤ n, deviationHull hk c ⊆ D.Ω j
  /-- The domains `Σ_j`, `j > n`, do not meet `H`. -/
  disjoint_hull : ∀ j, n < j → Disjoint (deviationHull hk c) (D.Ω j)
  /-- The data on the bonds of `T^{(n)}` in `H` are `V_n`. -/
  data_eq : ∀ b ∈ C.bondsWithin n hk.le (deviationHull hk c), V' n b.1 b.2 = Vn b.1 b.2
  /-- `R_{n+1} ≥ 8` (Core, the proof, "The place of `𝒪`": "since `M ≥ 8 M₂` and `R_{n+1} ≥ 8`"),
  by which `𝒪` lies within `⅝ M R_{n+1} a_{n+1}` of `□'` and `dist(Σ_nᶜ, 𝒪) > 27 M a_n`.  The Core
  draws it from `R ≥ 50` at the steps (`lem:old-tests`) and `def:admissible`(iii); it is a
  hypothesis on the cube system here, as `R_j ≥ 7` in `lem:plaquette-test-action`. -/
  eight_le_R : 8 ≤ C.R (n + 1)
  /-- The block-size condition `27 M ≥ r₁(½, δ₂)` of `eq:summation`, contained in
  `def:block-size` (the Core's `M ≥ M_*`), which the step "the plaquettes outside `N`" uses. -/
  summationR1_le : summationR1 C.L (1 / 2) Q.δ₂ ≤ 27 * (C.M : ℝ)
  /-- The condition on `γ` of `eq:deviation-cube`: `4 K₃ C_c C_s B₃ ε'' e^{-½ δ₂ M₂ R_{n+1}} ≤ ϑ_n`.
  -/
  cube_le : Q.K₃ * Q.ρ (K.B₃ * deviationEps L K.B₃ a) ((C.M₂ * C.R (n + 1) : ℕ) : ℝ) ≤
    (H.ϑ n).toReal
  /-- The condition on `γ` of the coordinates: `4 ε_n ≤ 100 L² B₃ ε''`. -/
  four_mul_ε_le : 4 * (H.ε n).toReal ≤ 100 * (L : ℝ) ^ 2 * K.B₃ * deviationEps L K.B₃ a

variable {H ℓ hk} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ} {Q : LocalisedBackgroundConstants} {a : ℝ} {P Q' : Finset (C.s (n + 1) hk).Idx}
  {c : (C.s (n + 1) hk).Idx} {Vn : GField G (C.cellNum n)}
  {D : DomainSeq C.toScales C.eM C.eM_le_mT 27} {V' : Data G C.toScales}
  {U' : SupportField G (univ : Finset (Site C.size))}

variable (K) in
/-- **The sequence `𝒮` of the cube** (Core, the proof of `lem:deviation-test-action`): the sequence
`Σ_1 ⊃ ⋯ ⊃ Σ_n ⊃ 𝒪` with the block size and the separation of the labels, which fits the numbers
of `thm:minimiser`. -/
structure IsDeviationSeq (D 𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27)
    (c : (C.s (n + 1) hk).Idx) : Prop where
  /-- `𝒮_j = Σ_j` for `j ≤ n`. -/
  Ω_eq : ∀ j ≤ n, 𝒮.Ω j = D.Ω j
  /-- `𝒮_{n+1} = 𝒪`. -/
  Ω_succ : 𝒮.Ω (n + 1) = deviationDomain hk c
  /-- `𝒮` has no domain above `𝒪`. -/
  Ω_succ_succ : 𝒮.Ω (n + 2) = ∅
  /-- `𝒮` fits the numbers of `thm:minimiser`. -/
  fits : K.Fits 𝒮

namespace DeviationTestSetting

variable (hS : H.DeviationTestSetting ℓ K hr hG eMc Q a P Q' c Vn D V' U')
include hS

/-- **The place of `𝒪` and the sequence of the cube** (Core, the proof of
`lem:deviation-test-action`, the first two steps): `𝒪` lies in `H`, outside `Ω_{n+1}` and in
`D₂`, at least four layers of cubes of `𝗋_{n+1}` from `Z_n`; and `Σ_1 ⊃ ⋯ ⊃ Σ_n ⊃ 𝒪` is a
sequence of domains with the block size `M` and the separation of the labels. -/
theorem exists_isDeviationSeq :
    ∃ 𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27, IsDeviationSeq K D 𝒮 c := by
  have hX := hS.hull_subset n le_rfl
  refine ⟨D.truncateSucc n (deviationDomain hk c) hk (isUnion_unionSites _)
    ((deviationDomain_subset_deviationHull hk c).trans hX)
    (fun _ ↦ distGE_compl_deviationDomain hk c hX hS.eight_le_R), ?_⟩
  exact
    { Ω_eq := fun _ hj ↦ DomainSeq.truncateSucc_Ω_of_le hj
      Ω_succ := DomainSeq.truncateSucc_Ω_succ
      Ω_succ_succ := DomainSeq.truncateSucc_Ω_of_lt (by omega)
      fits := ⟨hS.fits.L_eq, hS.fits.eM₁_le, hS.fits.R₂_mul_le, hS.fits.ten_mul_lt⟩ }

variable {𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27}

/-- **The bounds of `lem:block-bond-comparison` on the blocks of `𝒪`** (Core, the proof of
`lem:deviation-test-action`, "The coordinates"): every bond of `𝖻(𝒪)` lies in the two blocks
`B¹(c')` of a bond `c' ∈ 𝖼(𝒪)`, on which `M(V_n)(c') = M(V^{(n)})(c')`, the plaquettes of `V_n`
and of `V^{(n)}` are at most `η = 2 √N B₃ ε''` in the operator norm (by the plaquettes of `U` and of
`Ũ`, `thm:minimiser`(i) at `K`, the data of `𝒮` regular with `ε''` by `lem:two-minimisers`(i), and
`prop:regular-averages`(ii)), and their transports from the centres of the blocks are within `ε_n`
of `id` (by `χ_Ax ≠ 0` in `𝒪 ⊆ 𝖯¹ \ Ω_{n+1}`, and by `V^{(n)} = V_n` on the blocks outside `𝒪`).
The explicit conditions of `eq:deviation-a-star` on `a` make `lem:two-minimisers`(i) apply and
the minimal configuration `Ũ` of `𝒮` exist. -/
theorem blockBounds (ha : DeviationExplicitConstants K Q a) (h𝒮 : IsDeviationSeq K D 𝒮 c) :
    ∀ b ∈ C.bondsMeeting n hk.le (deviationDomain hk c), ∃ c' : Fin 4 × Site (C.cellNum (n + 1)),
      b.2 ∈ C.bondPts hk c' ∧ b.2 + unit _ b.1 ∈ C.bondPts hk c' ∧
      stepAverage C.toScales hr n hk Vn c'.1 c'.2 =
        stepAverage C.toScales hr n hk
          (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) c'.1 c'.2 ∧
      (∀ p ∈ plaquettesIn (C.bondPts hk c'),
        ‖((plaq Vn.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1‖ ≤
        2 * Real.sqrt N * K.B₃ * deviationEps L K.B₃ a) ∧
      (∀ p ∈ plaquettesIn (C.bondPts hk c'),
        ‖((plaq (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)).toConfig p.2.1 p.2.2
          p.1 : GLN) : Mat) - 1‖ ≤ 2 * Real.sqrt N * K.B₃ * deviationEps L K.B₃ a) ∧
      (∀ z ∈ C.bondPts hk c', ‖(((H.𝔱.transport n hk Vn z : G.carrier) : GLN) : Mat) - 1‖ ≤
        (H.ε n).toReal) ∧
      (∀ z ∈ C.bondPts hk c', ‖(((H.𝔱.transport n hk
        (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) z : G.carrier) : GLN) : Mat) -
          1‖ ≤ (H.ε n).toReal) := by
  sorry

/-- **The size of `B̃`** (Core, the proof of `lem:deviation-test-action`, `eq:deviation-size`): by
`eq:deviation-cube` (`lem:localised-background`(iii) for the sequence `𝒮`, as in the proof of
`lem:old-tests`(iii)) and the failed test, some bond `b ∈ (□'^{∼2})^* ⊆ 𝖻^*(𝒪)` has
`‖V_n(b) V^{(n)}(b)⁻¹ - id‖ > ϑ_n`, hence `‖B̃(b)‖ > ϑ_n`, and `β̃² > ϑ_n² / N_G`.  The closeness
`‖V_n(b) V^{(n)}(b)⁻¹ - id‖ ≤ b_⋆/2 < 1` on `𝖻(𝒪)` of the coordinates
(`exists_bondsDeviation_le`, from `lem:block-bond-comparison`) makes the series `B̃(b)` a
logarithm of `V_n(b) V^{(n)}(b)⁻¹`, so that `‖e^{iB̃(b)} - id‖ ≤ ‖B̃(b)‖`.  (A bound on `‖B̃(b)‖`
alone would not: the series `bondLog` is `0` where it diverges.) -/
theorem sq_vartheta_div_lt (ha : DeviationExplicitConstants K Q a) (h𝒮 : IsDeviationSeq K D 𝒮 c)
    (hcl : bondsDeviation (C.bondsMeeting n hk.le (deviationDomain hk c)) Vn
      (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) ≤
        ENNReal.ofReal (deviationBStar N L K.B₃ a / 2)) :
    (H.ϑ n).toReal ^ 2 / N <
      deviationSq c Vn (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) := by
  sorry

/-- **`𝖯_𝒪 ⊂ 𝖯_N`** (Core, the proof of `lem:deviation-test-action`, "Conclusion"): the points of
`T^{(n+1)}` in `𝒪` lie in `𝖯¹ \ Ω_{n+1}` (the place of `𝒪`), and in `N` for every `ρ > 0`, at the
weighted distance zero from an end of a bond of `𝖻(𝒪)`. -/
theorem cubeGaugePoints_subset {ρ : ℝ} (hρ : 0 < ρ) :
    cubeGaugePoints hk c ⊆ gaugePointsIn ℓ hk P Q'
      (D.deviationNbhd n hk.le (C.bondsMeeting n hk.le (deviationDomain hk c)) ρ) := by
  intro y hy
  set x := (C.cells (n + 1) hk).centre y
  have hO : x ∈ deviationDomain hk c := (mem_filter.1 hy).2
  refine mem_filter.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _,
    deviationDomain_subset_D₂ (hS.subset_D₃ hS.mem) hO⟩,
    disjoint_left.1 (disjoint_deviationDomain_newΩ hS.mem) hO⟩, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
  -- the cell of `x` of the layer `n` lies in `Σ_n`, at the weighted distance `0` from the first end
  -- of a bond of `𝖻(𝒪)` which starts there
  have hxD := hS.hull_subset n le_rfl (deviationDomain_subset_deviationHull hk c hO)
  have hO' : ((C.cells n hk.le).IsUnion (deviationDomain hk c)) :=
    (isUnion_unionSites _).of_dvd (C.cells_side_dvd_pi_succ hk)
  refine ⟨n, le_rfl, ((D.isUnion_cells hk.le).mem_iff_centre x).1 hxD,
    fun h ↦ absurd h (lt_irrefl n), (0, (C.cells n hk.le).cubeOf x),
    Scales.mem_bondsMeeting.2 (Or.inl ((hO'.mem_iff_centre x).1 hO)), ?_⟩
  rwa [DomainSeq.siteDist_self]

end DeviationTestSetting

/-! ### The coordinates, the expansion of the action and the plaquettes outside `N` -/

variable (hr : G.IsLogRadius r) (hG : G.LieInput)

/-- **The coordinates** (Core, the proof of `lem:deviation-test-action`, "The coordinates"): there
is a number `η₀ > 0` (that of `lem:block-bond-comparison`) such that if
`2400 √N L² B₃ ε'' ≤ η₀`, then `‖V_n(b) V^{(n)}(b)⁻¹ - id‖ ≤ b_⋆/2` on the bonds of `𝖻(𝒪)`: by
`lem:block-bond-comparison` with `η = 2 √N B₃ ε''` and `η' = ε_n`,
`‖V_n(b) V^{(n)}(b)⁻¹ - id‖ ≤ 4 ε_n + 2800 √N L² B₃ ε'' ≤ b_⋆/2`.  Since `b_⋆ ≤ 1`, the series
`B̃(b) = (1/i) log(V_n(b) V^{(n)}(b)⁻¹)` (`bondLog`) is then a genuine logarithm, with
`‖B̃(b)‖ ≤ b_⋆` (`exists_norm_bondLog_le`). -/
theorem exists_bondsDeviation_le :
    ∃ η₀ > 0, ∀ {K : MinimiserConstants G r L} {C : CubeSystem} {H : HistoryTests C G} {eMc n : ℕ}
      {ℓ : Label C n} {hk : n < C.k} {Q : LocalisedBackgroundConstants} {a : ℝ}
      {P Q' : Finset (C.s (n + 1) hk).Idx} {c : (C.s (n + 1) hk).Idx}
      {Vn : GField G (C.cellNum n)} {D : DomainSeq C.toScales C.eM C.eM_le_mT 27}
      {V' : Data G C.toScales} {U' : SupportField G (univ : Finset (Site C.size))}
      {𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27},
      H.DeviationTestSetting ℓ K hr hG eMc Q a P Q' c Vn D V' U' → IsDeviationSeq K D 𝒮 c →
      DeviationExplicitConstants K Q a →
      2400 * Real.sqrt N * (L : ℝ) ^ 2 * K.B₃ * deviationEps L K.B₃ a ≤ η₀ →
      bondsDeviation (C.bondsMeeting n hk.le (deviationDomain hk c)) Vn
          (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) ≤
        ENNReal.ofReal (deviationBStar N L K.B₃ a / 2) := by
  obtain ⟨η₀, hη₀, hcomp⟩ := exists_norm_mul_inv_sub_one_le_of_stepAverage_eq hr hG
  refine ⟨η₀, hη₀, fun {K C H eMc n ℓ hk Q a P Q' c Vn D V' U' 𝒮} hS h𝒮 ha hη ↦
    bondsDeviation_le_iff.2 fun b hb ↦ ?_⟩
  obtain ⟨c', h₁, h₂, havg, hp, hp', ht, ht'⟩ := hS.blockBounds ha h𝒮 b hb
  have hL : (C.L : ℝ) = L := by exact_mod_cast hS.minimiserSetting.L_eq
  have hB := K.B₃_pos
  have hε'' := deviationEps_nonneg (L := L) hB.le ha.pos.le
  have hN : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  -- `lem:block-bond-comparison` with `η = 2 √N B₃ ε''` and `η' = ε_n`
  have hdev := hcomp C.toScales H.𝔱 hS.𝔱_eq n hk c' Vn _ _ _
    (by rw [hL]; linarith) havg hp hp' ht ht' b.1 b.2 h₁ h₂
  have h4 := hS.four_mul_ε_le
  have : 100 * (L : ℝ) ^ 2 * K.B₃ * deviationEps L K.B₃ a ≤
      100 * Real.sqrt N * (L : ℝ) ^ 2 * K.B₃ * deviationEps L K.B₃ a := by
    have : 0 ≤ 100 * (L : ℝ) ^ 2 * K.B₃ * deviationEps L K.B₃ a := by positivity
    nlinarith
  -- `‖V_n(b) V^{(n)}(b)⁻¹ - id‖ ≤ 4 ε_n + 2800 √N L² B₃ ε'' ≤ b_⋆ / 2`
  rw [bondDeviation_le_ofReal_iff (div_nonneg ha.bStar_nonneg zero_le_two)]
  rw [deviationBStar, hL] at *
  nlinarith

/-- **The size of the coordinates** (Core, the proof of `lem:deviation-test-action`, "The
coordinates"): with the number `η₀` of `exists_bondsDeviation_le`, `‖B̃(b)‖ ≤ b_⋆` on the bonds of
`𝖻(𝒪)`, `B̃(b)` the logarithm of `V_n(b) V^{(n)}(b)⁻¹` (`lem:logarithm`). -/
theorem exists_norm_bondLog_le :
    ∃ η₀ > 0, ∀ {K : MinimiserConstants G r L} {C : CubeSystem} {H : HistoryTests C G} {eMc n : ℕ}
      {ℓ : Label C n} {hk : n < C.k} {Q : LocalisedBackgroundConstants} {a : ℝ}
      {P Q' : Finset (C.s (n + 1) hk).Idx} {c : (C.s (n + 1) hk).Idx}
      {Vn : GField G (C.cellNum n)} {D : DomainSeq C.toScales C.eM C.eM_le_mT 27}
      {V' : Data G C.toScales} {U' : SupportField G (univ : Finset (Site C.size))}
      {𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27},
      H.DeviationTestSetting ℓ K hr hG eMc Q a P Q' c Vn D V' U' → IsDeviationSeq K D 𝒮 c →
      DeviationExplicitConstants K Q a →
      2400 * Real.sqrt N * (L : ℝ) ^ 2 * K.B₃ * deviationEps L K.B₃ a ≤ η₀ →
      ∀ b ∈ C.bondsMeeting n hk.le (deviationDomain hk c),
        ‖bondLog Vn (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) b‖ ≤
          deviationBStar N L K.B₃ a := by
  obtain ⟨η₀, hη₀, hcl⟩ := exists_bondsDeviation_le hr hG
  exact ⟨η₀, hη₀, fun hS h𝒮 ha hη b hb ↦ norm_bondLog_le_of_bondDeviation_le
    ha.bStar_nonneg ha.bStar_le_one
    ((bondDeviation_le_bondsDeviation hb).trans (hcl hS h𝒮 ha hη))⟩

/-- **`eq:deviation-lower`** (Core, the proof of `lem:deviation-test-action`, "The action and the
gauge fixing"): there is a number `γ₀ > 0` (that of `thm:unit-lattice`(i)) and, for the numbers of
the minimiser and the block size `M = L^{eM}`, an upper bound `b_lower > 0` on `b_⋆` (the bounds
`b_⋆ ≤ ¼ a₈`, `b_⋆ ≤ ½ r_*`, `C_V b_⋆ ≤ ¼ γ₀` and the conditions on `ε₁ = b_⋆` of
`eq:deviation-a-star`; `C_V = 64 √N c_dom C_rl e^{640 κ₁} M⁸` and the condition `M ε₁ ≤ a₉` of
`thm:unit-lattice` depend on `M`) such that, in the setting of the lemma with the block size `M`,
if `‖V_n(b) V^{(n)}(b)⁻¹ - id‖ ≤ b_⋆/2` on `𝖻(𝒪)` (`exists_bondsDeviation_le`), so that the
coordinates `B̃` are the logarithms of `V_n V^{(n)}⁻¹` with `‖B̃‖ ≤ b_⋆`,
`A(U) - A(Ũ) + 𝐆(𝖯_𝒪, V_n) ≥ ¼ γ₀ β̃²`: by `eq:deviation-expansion`, `thm:unit-lattice`(i) and the
bounds of `lem:remainder-local` on the remainder. -/
theorem exists_mul_deviationSq_le :
    ∃ γ₀ > 0, ∀ (K : MinimiserConstants G r L) (Q : LocalisedBackgroundConstants) (eM : ℕ),
      ∃ bLower > 0,
      ∀ {C : CubeSystem} {H : HistoryTests C G} {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k}
      {a : ℝ} {P Q' : Finset (C.s (n + 1) hk).Idx} {c : (C.s (n + 1) hk).Idx}
      {Vn : GField G (C.cellNum n)} {D : DomainSeq C.toScales C.eM C.eM_le_mT 27}
      {V' : Data G C.toScales} {U' : SupportField G (univ : Finset (Site C.size))}
      {𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27}, C.eM = eM →
      H.DeviationTestSetting ℓ K hr hG eMc Q a P Q' c Vn D V' U' → IsDeviationSeq K D 𝒮 c →
      deviationBStar N L K.B₃ a ≤ bLower →
      bondsDeviation (C.bondsMeeting n hk.le (deviationDomain hk c)) Vn
          (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) ≤
        ENNReal.ofReal (deviationBStar N L K.B₃ a / 2) →
      γ₀ / 4 * deviationSq c Vn (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) ≤
        regionAction 1 (plaquettesIn univ) (U'.extend V'.background).toConfig -
          regionAction 1 (plaquettesIn univ)
            (H.deviationBackground hr hG K 𝒮 (U'.extend V'.background)).toConfig +
          H.𝔱.gaugeFixingFunction n hk (cubeGaugePoints hk c) Vn := by
  sorry

/-- **The plaquettes outside `N`** (Core, the proof of `lem:deviation-test-action`): for the numbers
of the minimiser there are numbers `C₄ ≥ 0` (`360 B₆ c₁(½, δ₂)(√N B₃ + 80 B₆ c₁(½, δ₂))`) and an
upper bound `b_outer > 0` on `b_⋆` (`b_⋆ ≤ 1/(4096 B₆ c₁(½, δ₂))`) such that, in the setting of the
lemma, if `‖V_n(b) V^{(n)}(b)⁻¹ - id‖ ≤ b_⋆/2` on `𝖻(𝒪)` (`exists_bondsDeviation_le`), then
for every radius `ρ`, with the neighbourhood `N` of the
radius `ρ`, `|A(1 - χ_N, U) - A(1 - χ_N, Ũ)| ≤ C₄ N_𝒪 e^{-½ δ₂ ρ} b_⋆²`: by
`prop:action-fluctuation`, `thm:background-field`(iv), `lem:weighted-action` and `eq:summation`,
whose hypothesis `27 M ≥ r₁(½, δ₂)` is the field `summationR1_le` of the setting, so that `C₄` and
`b_outer` do not depend on `M`. -/
theorem exists_abs_regionAction_compl_sub_le :
    ∀ (K : MinimiserConstants G r L) (Q : LocalisedBackgroundConstants), ∃ C₄, 0 ≤ C₄ ∧
      ∃ bOuter > 0,
      ∀ {C : CubeSystem} {H : HistoryTests C G} {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k}
      {a : ℝ} {P Q' : Finset (C.s (n + 1) hk).Idx} {c : (C.s (n + 1) hk).Idx}
      {Vn : GField G (C.cellNum n)} {D : DomainSeq C.toScales C.eM C.eM_le_mT 27}
      {V' : Data G C.toScales} {U' : SupportField G (univ : Finset (Site C.size))}
      {𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27},
      H.DeviationTestSetting ℓ K hr hG eMc Q a P Q' c Vn D V' U' → IsDeviationSeq K D 𝒮 c →
      deviationBStar N L K.B₃ a ≤ bOuter →
      bondsDeviation (C.bondsMeeting n hk.le (deviationDomain hk c)) Vn
          (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) ≤
        ENNReal.ofReal (deviationBStar N L K.B₃ a / 2) →
      ∀ ρ : ℝ,
        |regionAction 1 (plaquettesBasedIn
            (D.deviationNbhd n hk.le (C.bondsMeeting n hk.le (deviationDomain hk c)) ρ)ᶜ)
            (U'.extend V'.background).toConfig -
          regionAction 1 (plaquettesBasedIn
            (D.deviationNbhd n hk.le (C.bondsMeeting n hk.le (deviationDomain hk c)) ρ)ᶜ)
            (H.deviationBackground hr hG K 𝒮 (U'.extend V'.background)).toConfig| ≤
          C₄ * deviationBondCount L C.M (C.R (n + 1)) * Real.exp (-(Q.δ₂ / 2 * ρ)) *
            deviationBStar N L K.B₃ a ^ 2 := by
  sorry

/-! ### `lem:deviation-test-action` -/

/-- **`lem:deviation-test-action`** (Core): there is a number `γ₀ > 0` (that of
`thm:unit-lattice`(i)) and, for the numbers `K` of the minimiser and `Q` of
`lem:localised-background`, a number `C₄ ≥ 0` and, for every block size `M = L^{eM}`, thresholds `T`
(`eq:deviation-a-star`), such that for every `a = a_⋆` with the conditions
`DeviationActionConstants K Q T a`, in the setting of the lemma with the block size `M`
(`DeviationTestSetting`: a term of a step, a cube `□' ∈ 𝖰` at which the deviation test fails,
and a configuration `U` with the data regular with the constant `2a`),
`A(χ_N, U) + 𝐆(𝖯_N, V_n) ≥ γ₀ ϑ_n² / (8 N_G)`, `N` the neighbourhood of `𝖻(𝒪)` of the radius `r_𝖰`
(`eq:deviation-radius`) and `𝖯_N` the points of `𝖯¹ \ Ω_{n+1}` in `N`.  That `N` lies within the
`ℓ¹`-distance `(r_𝖰 + 4) a_n` of `𝒪` is `DomainSeq.exists_d1_le_of_mem_deviationNbhd`.

The proof follows the Core's: the sequence `𝒮` of the cube (`exists_isDeviationSeq`), the
coordinates (`exists_bondsDeviation_le`, from `lem:block-bond-comparison`), the size of `B̃`
(`sq_vartheta_div_lt`), `eq:deviation-lower` (`exists_mul_deviationSq_le`), the plaquettes
outside `N` (`exists_abs_regionAction_compl_sub_le`) and `𝖯_𝒪 ⊂ 𝖯_N` (`cubeGaugePoints_subset`),
with the nonnegativity of the actions and of the summands of `𝐆`, and the choice of `r_𝖰`
(`mul_exp_neg_deviationRadius_le`). -/
theorem exists_mul_sq_le_regionAction_add_gaugeFixingFunction :
    ∃ γ₀ > 0, ∀ (K : MinimiserConstants G r L) (Q : LocalisedBackgroundConstants), ∃ C₄, 0 ≤ C₄ ∧
      ∀ eM : ℕ, ∃ T : DeviationThresholds, ∀ a, DeviationActionConstants K Q T a →
      ∀ {C : CubeSystem} {H : HistoryTests C G} {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k}
      {P Q' : Finset (C.s (n + 1) hk).Idx} {c : (C.s (n + 1) hk).Idx}
      {Vn : GField G (C.cellNum n)} {D : DomainSeq C.toScales C.eM C.eM_le_mT 27}
      {V' : Data G C.toScales} {U' : SupportField G (univ : Finset (Site C.size))}, C.eM = eM →
      H.DeviationTestSetting ℓ K hr hG eMc Q a P Q' c Vn D V' U' →
      γ₀ / (8 * N) * (H.ϑ n).toReal ^ 2 ≤
        regionAction 1 (plaquettesBasedIn (D.deviationNbhd n hk.le
            (C.bondsMeeting n hk.le (deviationDomain hk c))
            (deviationRadius N Q.δ₂ C₄ γ₀ (deviationBondCount L C.M (C.R (n + 1)))
              (deviationBStar N L K.B₃ a) (H.ϑ n).toReal)))
          (U'.extend V'.background).toConfig +
        H.𝔱.gaugeFixingFunction n hk (gaugePointsIn ℓ hk P Q' (D.deviationNbhd n hk.le
            (C.bondsMeeting n hk.le (deviationDomain hk c))
            (deviationRadius N Q.δ₂ C₄ γ₀ (deviationBondCount L C.M (C.R (n + 1)))
              (deviationBStar N L K.B₃ a) (H.ϑ n).toReal))) Vn := by
  obtain ⟨η₀, hη₀, hcoord⟩ := exists_bondsDeviation_le hr hG
  obtain ⟨γ₀, hγ₀, hlow⟩ := exists_mul_deviationSq_le hr hG
  refine ⟨γ₀, hγ₀, fun K Q ↦ ?_⟩
  obtain ⟨C₄, hC₄, bOuter, hbO, hout⟩ := exists_abs_regionAction_compl_sub_le hr hG K Q
  refine ⟨C₄, hC₄, fun eM ↦ ?_⟩
  obtain ⟨bLower, hbL, hlow⟩ := hlow K Q eM
  refine ⟨⟨η₀, bLower, bOuter, hη₀, hbL, hbO⟩,
    fun a ha {C H eMc n ℓ hk P Q' c Vn D V' U'} heM hS ↦ ?_⟩
  set ρ := deviationRadius N Q.δ₂ C₄ γ₀ (deviationBondCount L C.M (C.R (n + 1)))
    (deviationBStar N L K.B₃ a) (H.ϑ n).toReal with hρ
  set X := D.deviationNbhd n hk.le (C.bondsMeeting n hk.le (deviationDomain hk c)) ρ
  obtain ⟨𝒮, h𝒮⟩ := hS.exists_isDeviationSeq
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hcl := hcoord hS h𝒮 ha.toDeviationExplicitConstants ha.blockBond
  have hlo := hlow heM hS h𝒮 ha.bStar_le_lower hcl
  have hou := (le_abs_self _).trans (hout hS h𝒮 ha.bStar_le_outer hcl ρ)
  have hsz := hS.sq_vartheta_div_lt ha.toDeviationExplicitConstants h𝒮 hcl
  have hsplit (V : GField G C.size) := regionAction_plaquettesBasedIn_add_compl X 1 V.toConfig
  have hÃ : 0 ≤ regionAction 1 (plaquettesBasedIn X)
      (H.deviationBackground hr hG K 𝒮 (U'.extend V'.background)).toConfig :=
    regionAction_nonneg (fun _ _ ↦ zero_le_one) (GField.isGaugeField_toConfig _)
  have hA : 0 ≤ regionAction 1 (plaquettesBasedIn X) (U'.extend V'.background).toConfig :=
    regionAction_nonneg (fun _ _ ↦ zero_le_one) (GField.isGaugeField_toConfig _)
  have hρ₀ : 0 < ρ := zero_lt_one.trans_le (one_le_deviationRadius _ _ _ _ _ _ _)
  have hGF := H.𝔱.gaugeFixingFunction_mono n hk (hS.cubeGaugePoints_subset hρ₀) Vn
  have hGF₀ := H.𝔱.gaugeFixingFunction_nonneg n hk (gaugePointsIn ℓ hk P Q' X) Vn
  rcases (ENNReal.toReal_nonneg (a := H.ϑ n)).eq_or_lt with hϑ | hϑ
  · rw [← hϑ]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    linarith
  -- the choice of `r_𝖰`
  have hrad := mul_exp_neg_deviationRadius_le (N := N) (bStar := deviationBStar N L K.B₃ a)
    Q.δ₂_pos hγ₀ hϑ (mul_nonneg hC₄ (Nat.cast_nonneg (deviationBondCount L C.M (C.R (n + 1)))))
  have hβ : γ₀ / 4 * ((H.ϑ n).toReal ^ 2 / N) ≤
      γ₀ / 4 * deviationSq c Vn (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) :=
    mul_le_mul_of_nonneg_left hsz.le (by positivity)
  have heq : γ₀ / 4 * ((H.ϑ n).toReal ^ 2 / N) = 2 * (γ₀ * (H.ϑ n).toReal ^ 2 / (8 * N)) := by
    field_simp
    ring
  have heq' : γ₀ / (8 * N) * (H.ϑ n).toReal ^ 2 = γ₀ * (H.ϑ n).toReal ^ 2 / (8 * N) := by ring
  rw [← hsplit, ← hsplit] at hlo
  linarith

end HistoryTests

end WilsonLoop

end CoreLean
