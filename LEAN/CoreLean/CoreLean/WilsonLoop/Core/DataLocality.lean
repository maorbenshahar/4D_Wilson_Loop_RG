import CoreLean.WilsonLoop.Core.MinimiserLocality

/-!
# Functions of the multiscale data which read some of the bonds only

The data `V = (V_i)_i` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:regular-data`)
are fields on the bonds of all the lattices `T^{(i)}` (`CoreLean.WilsonLoop.Data`).  Seen as one
function on the bonds of all the scales (`Data.toBond`), a function `F` of the data *reads the
bonds of `B` only* if it takes the same value at two data which agree on `B`
(`CoreLean.WilsonLoop.Data.DependsOn`); this is Mathlib's `DependsOn` through that identification
(`Data.dependsOn_iff`).  The locality statements of the Core are of this kind: the measure of the
box of a component reads the field in it (`def:box-weight`(ii)), the groups of different components
act on different bonds (the proof of `lem:r-decomposition`), and the minimiser on a union of cells
reads the data in it (`thm:minimiser`, `lem:average`(ii)).

## Main definitions

* `CoreLean.WilsonLoop.Scales.Bond`: the bonds of all the scales;
  `Scales.bondsUpTo n W`: those of the scales `i ≤ n` with both end-centres in `W`;
  `Scales.bondsFrom n`: all those of the scales `i ≥ n`.
* `CoreLean.WilsonLoop.Data.toBond`, `Data.ofBond`, `Data.bondEquiv`: the data as a function on the
  bonds of all the scales.
* `CoreLean.WilsonLoop.Data.DependsOn F B`: `F` reads the data on the bonds of `B` only.

## Main statements

* `Data.dependsOn_iff`: `Data.DependsOn F B` is Mathlib's `DependsOn (F ∘ Data.ofBond) B`;
  `Data.eqOn_bondsUpTo_iff`, `Data.dependsOn_bondsUpTo_iff`: agreement on `bondsUpTo n W` is
  `Data.EqOnBondsUpTo n W`.
* The closure of `Data.DependsOn` under `mono`, constants, `comp`, `comp₂`, products and sums,
  finite products and sums, functions of a parameter (`Data.dependsOn_pi`), integrals over a
  parameter (`Data.dependsOn_integral`), `if … then … else` (`Data.dependsOn_ite`) and
  precomposition with a map of data (`Data.DependsOn.comp_data`, `Data.DependsOn.comp_gauge`).
* `Data.eqOn_gauge_of_forall`, `Data.eqOn_gauge_bondsUpTo`: a gauge transformation fixes the data
  on the bonds at both of whose end-centres it is `1`; `Data.eqOn_gauge_iff`: agreement on any set
  of bonds survives a common gauge transformation.
* `Data.EqOnBondsUpTo.measurableAxialMinimiser_eq`, `Data.dependsOn_measurableAxialMinimiser`: the
  measurable minimiser on a union `W` of cells of `T^{(n)}` reads the data on `bondsUpTo n W` only.

## Implementation notes

* **Why a predicate of its own.**  `Data G S` is curried three times, and the type of the sites of
  the scale `i` depends on `i`; Mathlib's `DependsOn` reaches it through the uncurrying
  `Data.toBond` only.  `Data.DependsOn` is stated with `Set.EqOn V.toBond V'.toBond B`, so the
  whole API of `Set.EqOn` (`mono`, `union`, `symm`, `trans`) applies to the agreement.
* `measurableOrConst_apply_congr` belongs next to `measurableOrConst`
  (`ForMathlib/MeasureTheory/MeasurableOrConst.lean`), which has many downstream modules.

## References

* Core, `def:regular-data`, `lem:average`(ii), (iii), `thm:minimiser`, `def:box-weight`(ii),
  `lem:stage-invariance`, `lem:r-decomposition`.
-/

open Finset MeasureTheory

/-- **`measurableOrConst f b` takes equal values where `f` does.**  Belongs next to
`measurableOrConst` (`ForMathlib/MeasureTheory/MeasurableOrConst.lean`). -/
theorem measurableOrConst_apply_congr {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} {b : β} {x y : α} (h : f x = f y) :
    measurableOrConst f b x = measurableOrConst f b y := by
  by_cases hf : Measurable f
  · simp only [measurableOrConst_of_measurable hf, h]
  · simp only [measurableOrConst_of_not_measurable hf]

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### The bonds of all the scales -/

namespace Scales

variable (S : Scales)

/-- **The bonds of all the scales**: a bond `(μ, y)` of the lattice `T^{(i)}`, together with its
scale `i`. -/
abbrev Bond : Type := Σ i, Fin 4 × Site (S.cellNum i)

/-- **The bonds of the scales `i ≤ n` with both end-centres in `W`**: the bonds on which data which
agree up to the order `n` on the bonds in `W` agree (`Data.eqOn_bondsUpTo_iff`). -/
def bondsUpTo (n : ℕ) (W : Finset (Site S.size)) : Set S.Bond :=
  {b | ∃ hi : b.1 ≤ S.k, b.1 ≤ n ∧ b.2 ∈ bondsIn ((S.cells b.1 hi).pointsIn W)}

/-- **All the bonds of the scales `i ≥ n`.** -/
def bondsFrom (n : ℕ) : Set S.Bond := {b | n ≤ b.1}

variable {S} {n n' : ℕ} {W W' : Finset (Site S.size)}

/-- A bond lies in `bondsUpTo n W` iff its scale is at most `n` and the centres of the cells of
its two ends lie in `W`. -/
theorem mem_bondsUpTo {b : S.Bond} :
    b ∈ S.bondsUpTo n W ↔ ∃ hi : b.1 ≤ S.k, b.1 ≤ n ∧ (S.cells b.1 hi).centre b.2.2 ∈ W ∧
      (S.cells b.1 hi).centre (b.2.2 + unit _ b.2.1) ∈ W := by
  exact exists_congr fun _ ↦ and_congr_right' <|
    mem_bondsIn.trans (and_congr CubeGrid.mem_pointsIn CubeGrid.mem_pointsIn)

@[simp]
theorem mem_bondsFrom {b : S.Bond} : b ∈ S.bondsFrom n ↔ n ≤ b.1 := Iff.rfl

theorem bondsUpTo_mono (hn : n ≤ n') (hW : W ⊆ W') : S.bondsUpTo n W ⊆ S.bondsUpTo n' W' :=
  fun _ ⟨hi, hin, hb⟩ ↦ ⟨hi, hin.trans hn, bondsIn_mono (CubeGrid.pointsIn_mono hW) hb⟩

theorem bondsFrom_anti (h : n ≤ n') : S.bondsFrom n' ⊆ S.bondsFrom n :=
  fun _ hb ↦ h.trans hb

end Scales

/-! ### The data as a function on the bonds -/

namespace Data

variable {G : GaugeGroup N} {S : Scales} {α β γ : Type*}

/-- **The data as a function on the bonds of all the scales.** -/
def toBond (V : Data G S) : S.Bond → G.carrier := fun b ↦ V b.1 b.2.1 b.2.2

/-- **A function on the bonds of all the scales as data.** -/
def ofBond (f : S.Bond → G.carrier) : Data G S := fun i μ y ↦ f ⟨i, μ, y⟩

@[simp]
theorem toBond_apply (V : Data G S) (b : S.Bond) : V.toBond b = V b.1 b.2.1 b.2.2 := rfl

@[simp]
theorem ofBond_apply (f : S.Bond → G.carrier) (i : ℕ) (μ : Fin 4) (y : Site (S.cellNum i)) :
    ofBond f i μ y = f ⟨i, μ, y⟩ := rfl

@[simp]
theorem ofBond_toBond (V : Data G S) : ofBond V.toBond = V := rfl

@[simp]
theorem toBond_ofBond (f : S.Bond → G.carrier) : (ofBond f).toBond = f := rfl

variable (G S) in
/-- **The data are the functions on the bonds of all the scales.** -/
@[simps]
def bondEquiv : Data G S ≃ (S.Bond → G.carrier) where
  toFun := toBond
  invFun := ofBond
  left_inv _ := rfl
  right_inv _ := rfl

theorem toBond_injective : Function.Injective (toBond (G := G) (S := S)) :=
  (bondEquiv G S).injective

/-! ### The predicate -/

/-- **`F` reads the data on the bonds of `B` only**: it takes the same value at two data which agree
on `B`.  This is Mathlib's `DependsOn` for the data as a function on the bonds
(`Data.dependsOn_iff`). -/
def DependsOn (F : Data G S → α) (B : Set S.Bond) : Prop :=
  ∀ ⦃V V' : Data G S⦄, Set.EqOn V.toBond V'.toBond B → F V = F V'

variable {F F' : Data G S → α} {B B' : Set S.Bond}

/-- **`Data.DependsOn` is Mathlib's `DependsOn`** for the data as a function on the bonds. -/
theorem dependsOn_iff : DependsOn F B ↔ _root_.DependsOn (F ∘ ofBond) B :=
  ⟨fun h _ _ hxy ↦ h hxy, fun h _ _ hVV' ↦ h hVV'⟩

/-- Every function reads all the bonds. -/
theorem dependsOn_univ (F : Data G S → α) : DependsOn F Set.univ :=
  fun _ _ h ↦ congrArg F (toBond_injective (funext fun b ↦ h (Set.mem_univ b)))

/-- A constant reads no bond. -/
theorem dependsOn_const (a : α) : DependsOn (fun _ : Data G S ↦ a) B :=
  fun _ _ _ ↦ rfl

/-- A function which reads `B` only reads every larger set only. -/
theorem DependsOn.mono (hF : DependsOn F B) (h : B ⊆ B') : DependsOn F B' :=
  fun _ _ hV ↦ hF (hV.mono h)

/-- A function of a function which reads `B` only reads `B` only. -/
theorem DependsOn.comp (hF : DependsOn F B) (k : α → β) : DependsOn (fun V ↦ k (F V)) B :=
  fun _ _ hV ↦ congrArg k (hF hV)

/-- A function of two functions which read `B` only reads `B` only. -/
theorem DependsOn.comp₂ {F' : Data G S → β} (hF : DependsOn F B) (hF' : DependsOn F' B)
    (op : α → β → γ) : DependsOn (fun V ↦ op (F V) (F' V)) B :=
  fun _ _ hV ↦ congrArg₂ op (hF hV) (hF' hV)

@[to_additive]
theorem DependsOn.mul [Mul α] (hF : DependsOn F B) (hF' : DependsOn F' B) :
    DependsOn (fun V ↦ F V * F' V) B :=
  hF.comp₂ hF' (· * ·)

theorem dependsOn_finsetProd [CommMonoid α] {ι : Type*} (s : Finset ι) {F : ι → Data G S → α}
    (hF : ∀ i ∈ s, DependsOn (F i) B) : DependsOn (fun V ↦ ∏ i ∈ s, F i V) B :=
  fun _ _ hV ↦ prod_congr rfl fun i hi ↦ hF i hi hV

theorem dependsOn_finsetSum [AddCommMonoid α] {ι : Type*} (s : Finset ι) {F : ι → Data G S → α}
    (hF : ∀ i ∈ s, DependsOn (F i) B) : DependsOn (fun V ↦ ∑ i ∈ s, F i V) B :=
  fun _ _ hV ↦ sum_congr rfl fun i hi ↦ hF i hi hV

/-- **A family of functions which read `B` only, as one function with values in the functions on
the parameters, reads `B` only.** -/
theorem dependsOn_pi {F : γ → Data G S → α} (hF : ∀ a, DependsOn (F a) B) :
    DependsOn (fun V a ↦ F a V) B :=
  fun _ _ hV ↦ funext fun a ↦ hF a hV

/-- **The integral over a parameter of functions which read `B` only reads `B` only.** -/
theorem dependsOn_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace γ] (μ : Measure γ) {F : γ → Data G S → E} (hF : ∀ a, DependsOn (F a) B) :
    DependsOn (fun V ↦ ∫ a, F a V ∂μ) B :=
  (dependsOn_pi hF).comp fun f ↦ ∫ a, f a ∂μ

/-- **A function defined by cases on a condition, all of which read `B` only, reads `B` only.** -/
theorem dependsOn_ite {p : Data G S → Prop} [DecidablePred p] (hp : DependsOn p B)
    (hF : DependsOn F B) (hF' : DependsOn F' B) :
    DependsOn (fun V ↦ if p V then F V else F' V) B := by
  intro V V' hV
  have hpV : p V ↔ p V' := Iff.of_eq (hp hV)
  by_cases h : p V
  · simp only [h, hpV.1 h, ite_true, hF hV]
  · simp only [h, mt hpV.2 h, ite_false, hF' hV]

/-- **Precomposition with a map of data which reads `B'` on `B`.** -/
theorem DependsOn.comp_data (hF : DependsOn F B) {T : Data G S → Data G S}
    (hT : ∀ ⦃V V'⦄, Set.EqOn V.toBond V'.toBond B' → Set.EqOn (T V).toBond (T V').toBond B) :
    DependsOn (fun V ↦ F (T V)) B' :=
  fun _ _ hV ↦ hF (hT hV)

/-! ### Agreement up to an order on the bonds in a set -/

/-- **Agreement on `bondsUpTo n W` is `Data.EqOnBondsUpTo n W`.** -/
theorem eqOn_bondsUpTo_iff {n : ℕ} {W : Finset (Site S.size)} {V V' : Data G S} :
    Set.EqOn V.toBond V'.toBond (S.bondsUpTo n W) ↔ V.EqOnBondsUpTo n W V' :=
  ⟨fun h i hi hin b hb ↦ h (x := ⟨i, b⟩) ⟨hi, hin, hb⟩,
    fun h b ⟨hi, hin, hb⟩ ↦ h b.1 hi hin b.2 hb⟩

/-- **A function reads `bondsUpTo n W` only iff it takes the same value at data which agree up to
the order `n` on the bonds in `W`.** -/
theorem dependsOn_bondsUpTo_iff {n : ℕ} {W : Finset (Site S.size)} :
    DependsOn F (S.bondsUpTo n W) ↔ ∀ ⦃V V'⦄, V.EqOnBondsUpTo n W V' → F V = F V' :=
  forall₂_congr fun _ _ ↦ imp_congr_left eqOn_bondsUpTo_iff

/-! ### Gauge transformations -/

/-- **A gauge transformation fixes the data on the bonds at both of whose end-centres it is
`1`.** -/
theorem eqOn_gauge_of_forall {w : Site S.size → G.carrier} (V : Data G S)
    (hw : ∀ b ∈ B, ∀ hi : b.1 ≤ S.k, ∀ z : Site (S.cellNum b.1),
      (z = b.2.2 ∨ z = b.2.2 + unit _ b.2.1) → w ((S.cells b.1 hi).centre z) = 1) :
    Set.EqOn (V.gauge w).toBond V.toBond B := by
  intro b hb
  by_cases hi : b.1 ≤ S.k
  · simp only [toBond, gauge_apply_of_le _ _ hi, GField.gauge, hw b hb hi _ (Or.inl rfl),
      hw b hb hi _ (Or.inr rfl), one_mul, inv_one, mul_one]
  · simp [toBond, gauge_apply_of_not_le _ _ hi]

/-- **A gauge transformation which is `1` on `W` fixes the data on the bonds in `W`.** -/
theorem eqOn_gauge_bondsUpTo {n : ℕ} {W : Finset (Site S.size)} {w : Site S.size → G.carrier}
    (V : Data G S) (hw : ∀ x ∈ W, w x = 1) :
    Set.EqOn (V.gauge w).toBond V.toBond (S.bondsUpTo n W) := by
  refine eqOn_gauge_of_forall V fun b hb hi z hz ↦ ?_
  obtain ⟨hi', -, h₁, h₂⟩ := Scales.mem_bondsUpTo.1 hb
  rcases hz with rfl | rfl
  exacts [hw _ h₁, hw _ h₂]

/-- **Agreement on a set of bonds survives a common gauge transformation** (Core,
`lem:average`(iii)). -/
theorem eqOn_gauge_iff {w : Site S.size → G.carrier} {V V' : Data G S} :
    Set.EqOn (V.gauge w).toBond (V'.gauge w).toBond B ↔ Set.EqOn V.toBond V'.toBond B := by
  refine forall₂_congr fun b _ ↦ ?_
  by_cases hi : b.1 ≤ S.k
  · simp only [toBond, gauge_apply_of_le _ _ hi]
    exact GField.gauge_apply_eq_iff _ _ _ _ _
  · simp [toBond, gauge_apply_of_not_le _ _ hi]

/-- **A function which reads `B` only, after a gauge transformation, reads `B` only.** -/
theorem DependsOn.comp_gauge (hF : DependsOn F B) (w : Site S.size → G.carrier) :
    DependsOn (fun V ↦ F (V.gauge w)) B :=
  hF.comp_data fun _ _ hV ↦ eqOn_gauge_iff.2 hV

end Data

/-! ### The minimiser on a union of cells -/

namespace Data

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} {hr : G.IsLogRadius r} {D : DomainSeq S e he R}
  {W : Finset (Site S.size)} {hG : G.LieInput} {𝔱 : TransportRule G S} {a₀v a₁v : ℝ} {n : ℕ}

/-- **The measurable minimiser on a union of cells reads the data in it only** (Core,
`thm:minimiser` on a support, `lem:average`(ii)): `Data.EqOnBondsUpTo.axialMinimiser_eq` for
`measurableAxialMinimiser`. -/
theorem EqOnBondsUpTo.measurableAxialMinimiser_eq {V V' : Data G S} (h : V.EqOnBondsUpTo n W V')
    (hn : n ≤ S.k) (hW : (S.cells n hn).IsUnion W) (hΩ1 : D.Ω 1 ⊆ W) (hΩ : D.Ω (n + 1) = ∅) :
    measurableAxialMinimiser hr D W hG 𝔱 a₀v a₁v V =
      measurableAxialMinimiser hr D W hG 𝔱 a₀v a₁v V' :=
  measurableOrConst_apply_congr (h.axialMinimiser_eq hn hW hΩ1 hΩ)

/-- **The measurable minimiser on a union `W` of cells of `T^{(n)}` reads the data on
`bondsUpTo n W` only** (Core, `thm:minimiser` on a support, `lem:average`(ii)), if `Ω₁ ⊆ W` and
`Ω_{n+1} = ∅`. -/
theorem dependsOn_measurableAxialMinimiser (hn : n ≤ S.k) (hW : (S.cells n hn).IsUnion W)
    (hΩ1 : D.Ω 1 ⊆ W) (hΩ : D.Ω (n + 1) = ∅) :
    DependsOn (measurableAxialMinimiser hr D W hG 𝔱 a₀v a₁v) (S.bondsUpTo n W) :=
  dependsOn_bondsUpTo_iff.2 fun _ _ h ↦ h.measurableAxialMinimiser_eq hn hW hΩ1 hΩ

end Data

end WilsonLoop

end CoreLean
