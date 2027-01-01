import FlowTemporalZoneBagLoops

/-!
Extract only forward heap preservation from the original relations.
These lemmas make no assumption that a Duration was placed at a
particular free index or that the source symbol supply is retained.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneBagComposition
open Objects Objects.Temporal TemporalZoneBag
open Values (Number Text)
open GeneratorMeta (V key ascii)
open TemporalTypes (Part Bag Atom Stored Access Clean)
open TemporalInvalid (Realm Site Live text)
open ZoneString (Zone label Verdict)
open ISO.Bounds (zoneNS)
open TemporalZone (Expected Form Zones)
open TemporalTransfer (Bound Output record)
open TemporalZoneComposition (Models Plan Code Trace seq seq_iff bind_iff lift lift_iff lifted_step
  unchanged unchangedLabels chain Preserved Executes models_iff)
open TemporalWorld (Machine ensure ensure_iff)
open Flow (Runs)
variable {S A T : Type} {sys : Machine S} {w u t h : World S} {r : Realm} {strict : Bool}
  {zs zt zu : Zones} {global : Object} {k : TemporalZoneBag.Kind} {x : Text} {z : Zone} {d : Civil}
  {i j l : ObjectId} {a : Item} {b : Option Point} {p : Point} {n : Int}
  {g : Block} {q : Group} {prog : TemporalZoneBag.Program} {choice : Verdict}
  {goal : TemporalZoneBag.Goal} {enabled rev : Bool} {dur : Duration}
open TemporalTransferComposition (binding binding_iff reads)
open TemporalInfinity (Series Sequence)
open TemporalZoneComposition (Loop)
variable {v : Option Point}
variable {w₀ u₀ t₀ : World T} {r₀ : Realm} {i₀ j₀ : ObjectId} {mode : Bool}


theorem enter_frame (old : Enter strict r b i g v j w t) : w.extendsHeap t := by
  unfold Enter at old
  split at old
  · exact prepared_frame old
  · cases old.2.2;exact World.unchanged _

theorem step_frame (old : Step strict r k b i g x w t) : w.extendsHeap t := by
  obtain ⟨_,_,_,_,entry,items⟩ := old
  exact World.append (enter_frame entry) (series_history call_frame items).1

theorem block_frame (old : Execute strict r k b i g w t) : w.extendsHeap t :=
  (loop_history (r:=r) (xs:=g.xs) (form:=g.form)
    (f:=Step strict r k b i g) step_frame old).1.1

theorem group_frame (old : Run strict r k q w t) : w.extendsHeap t := by
  obtain ⟨i,u,prep,blocks,_⟩ := old
  exact World.append (prepared_frame prep) (series_history block_frame blocks).1

theorem entered_anchor (outer : Anchor r b i) (old : Enter strict r b i g v j w t) :
    Anchor r v j := by
  unfold Enter at old
  split at old
  · exact (prepared_check old).2
  · obtain ⟨rfl,rfl,_⟩ := old
    exact outer

theorem reenter (live : State r k w) (src : Peer r w b i)
    (old : Enter mode r₀ b i₀ g v j₀ w₀ u₀) :
    ∃ j u, Enter strict r b i g v j w u ∧ Peer r u v j ∧ w.extendsHeap u := by
  cases eq : g.dynamic with
  | false =>
    rw [Enter,eq,ite_eq_right (by decide : false ≠ true)] at old
    cases old.1
    refine ⟨i,w,?_,src,World.unchanged _⟩
    rw [Enter,eq,ite_eq_right (by decide : false ≠ true)]
    exact ⟨rfl,rfl,rfl⟩
  | true =>
    rw [Enter,eq,ite_eq_left rfl] at old
    obtain ⟨j,u,made,peer,wu⟩ := remake (strict:=strict) live old
    refine ⟨j,u,?_,peer,wu⟩
    rw [Enter,eq,ite_eq_left rfl]
    exact made

end JsProof.Test262.TemporalZoneBagComposition
