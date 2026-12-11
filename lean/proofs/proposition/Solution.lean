-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Combinatorics.Graph.Coloring.AvalOrientationMultiset

universe u v

open D5.S3.Combinatorics.Graph.Coloring

namespace AvalQuestion55

open scoped Classical

private def toUpstream {V : Type u} {G : SimpleGraph V} (D : Orientation G) :
    OrientationCoefficients.Orientation G where
  arc := Orientation.arc D
  edge_iff a b := (D.property a b).1
  asymm := by
    intro a b hab hba
    exact Bool.false_ne_true (((D.property a b).2 hab).symm.trans hba)

private noncomputable def ofUpstream {V : Type u} {G : SimpleGraph V}
    (D : OrientationCoefficients.Orientation G) : Orientation G := by
  classical
  refine ⟨fun a b => decide (D.arc a b), ?_⟩
  intro a b
  constructor
  · simpa only [decide_eq_true_eq] using D.edge_iff a b
  · intro hab
    exact decide_eq_false (D.asymm (of_decide_eq_true hab))

private theorem upstreamOrientation_eq {V : Type u} {G : SimpleGraph V}
    {D E : OrientationCoefficients.Orientation G} (h : D.arc = E.arc) : D = E := by
  cases D
  cases E
  cases h
  rfl

private noncomputable def orientationEquiv {V : Type u} (G : SimpleGraph V) :
    Orientation G ≃ OrientationCoefficients.Orientation G where
  toFun := toUpstream
  invFun := ofUpstream
  left_inv D := by
    apply Subtype.ext
    funext a b
    simp only [ofUpstream, toUpstream, Orientation.arc, Bool.decide_eq_true]
  right_inv D := by
    apply upstreamOrientation_eq
    funext a b
    simp only [toUpstream, ofUpstream, Orientation.arc, decide_eq_true_eq]

-- The forward map uses the very same arc predicate in both ascent counts.
private theorem paperCoefficients_orientationEquiv {V : Type u} [Fintype V]
    {G : SimpleGraph V} (D : Orientation G) :
    AvalOrientationMultiset.paperCoefficients (orientationEquiv G D) =
      paperCoefficients D := rfl

private theorem paperMultiset_eq {V : Type u} [Fintype V] (G : SimpleGraph V) :
    AvalOrientationMultiset.paperMultiset G = paperMultiset G := by
  have allOrientations :
      (Finset.univ : Finset (OrientationCoefficients.Orientation G)).val =
        (Finset.univ : Finset (Orientation G)).val.map (orientationEquiv G) :=
    (Multiset.map_univ_val_equiv (orientationEquiv G)).symm
  simp only [AvalOrientationMultiset.paperMultiset, paperMultiset, allOrientations,
    Multiset.map_map, Function.comp_def, paperCoefficients_orientationEquiv]

end AvalQuestion55

theorem wishpool_solution : wishpool_target_prop.{u, v} := by
  intro V W instV instW G H hG hH h
  apply D5.S3.Combinatorics.Graph.Coloring.AvalOrientationMultiset.result.{u, v} G H hG hH
  simpa only [AvalQuestion55.paperMultiset_eq] using h
