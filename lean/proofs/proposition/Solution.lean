-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Combinatorics.Graph.Coloring.AvalOrientationMultiset

universe u v

open D5.S3.Combinatorics.Graph.Coloring

open scoped Classical

private def avalQuestion55ToUpstream {V : Type u} {G : SimpleGraph V}
    (D : AvalQuestion55.Orientation G) :
    OrientationCoefficients.Orientation G where
  arc := AvalQuestion55.Orientation.arc D
  edge_iff a b := (D.property a b).1
  asymm := by
    intro a b hab hba
    exact Bool.false_ne_true (((D.property a b).2 hab).symm.trans hba)

private noncomputable def avalQuestion55OfUpstream {V : Type u} {G : SimpleGraph V}
    (D : OrientationCoefficients.Orientation G) : AvalQuestion55.Orientation G := by
  classical
  refine ⟨fun a b => decide (D.arc a b), ?_⟩
  intro a b
  constructor
  · simpa only [decide_eq_true_eq] using D.edge_iff a b
  · intro hab
    exact decide_eq_false (D.asymm (of_decide_eq_true hab))

private theorem avalQuestion55UpstreamOrientationEq {V : Type u} {G : SimpleGraph V}
    {D E : OrientationCoefficients.Orientation G} (h : D.arc = E.arc) : D = E := by
  cases D
  cases E
  cases h
  rfl

private noncomputable def avalQuestion55OrientationEquiv {V : Type u} (G : SimpleGraph V) :
    AvalQuestion55.Orientation G ≃ OrientationCoefficients.Orientation G where
  toFun := avalQuestion55ToUpstream
  invFun := avalQuestion55OfUpstream
  left_inv D := by
    apply Subtype.ext
    funext a b
    simp only [avalQuestion55OfUpstream, avalQuestion55ToUpstream, AvalQuestion55.Orientation.arc, Bool.decide_eq_true]
  right_inv D := by
    apply avalQuestion55UpstreamOrientationEq
    funext a b
    simp only [avalQuestion55ToUpstream, avalQuestion55OfUpstream, AvalQuestion55.Orientation.arc, decide_eq_true_eq]

-- The forward map uses the very same arc predicate in both ascent counts.
private theorem avalQuestion55PaperCoefficientsOrientationEquiv {V : Type u} [Fintype V]
    {G : SimpleGraph V} (D : AvalQuestion55.Orientation G) :
    AvalOrientationMultiset.paperCoefficients (avalQuestion55OrientationEquiv G D) =
      AvalQuestion55.paperCoefficients D := rfl

private theorem avalQuestion55PaperMultisetEq {V : Type u} [Fintype V] (G : SimpleGraph V) :
    AvalOrientationMultiset.paperMultiset G = AvalQuestion55.paperMultiset G := by
  have allOrientations :
      (Finset.univ : Finset (OrientationCoefficients.Orientation G)).val =
        (Finset.univ : Finset (AvalQuestion55.Orientation G)).val.map
          (avalQuestion55OrientationEquiv G) :=
    (Multiset.map_univ_val_equiv (avalQuestion55OrientationEquiv G)).symm
  simp only [AvalOrientationMultiset.paperMultiset, AvalQuestion55.paperMultiset, allOrientations,
    Multiset.map_map, Function.comp_def, avalQuestion55PaperCoefficientsOrientationEquiv]

theorem wishpool_solution : wishpool_target_prop.{u, v} := by
  intro V W instV instW G H hG hH h
  apply D5.S3.Combinatorics.Graph.Coloring.AvalOrientationMultiset.result.{u, v} G H hG hH
  simpa only [avalQuestion55PaperMultisetEq] using h
