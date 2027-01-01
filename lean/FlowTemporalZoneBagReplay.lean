import FlowTemporalZoneBagRebuild

/-!
A prior answer fixes the observed fact, not the new post-state.
Read the receiver and build the appropriate object, duration or
caught exception in the current world. Bindings use the new
identity and Script mode.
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


theorem replay_answer (live : State r k w)
    (old : Returned j₀ mode rev x z n r₀ w₀ t₀ k b goal) :
    ∃ t, Answer j strict rev x z n r w t k b goal := by
  cases old with
  | label _ same _ => exact ⟨w,.label (TemporalTransfer.bound _ _ _) same rfl⟩
  | zero _ eq _ => exact ⟨w,.zero (TemporalTransfer.bound _ _ _) eq rfl⟩
  | compared small _ => exact ⟨w,.compared small rfl⟩
  | equal coord zone _ => exact ⟨w,.equal coord zone rfl⟩
  | distance side result =>
    obtain ⟨t,new⟩ := remeasure live result
    exact ⟨t,.distance side new⟩

theorem replay_finish (live : State r k w) (src : Peer r w b i)
    (old : Finish mode r₀ k b i₀ a x w₀ t₀ choice) :
    ∃ t, Finished strict r k b i a x choice w t := by
  cases choice with
  | invalid =>
    obtain ⟨t,caught,_⟩ := TemporalInvalid.caught live.active
    exact ⟨t,old.1,caught⟩
  | valid z =>
    obtain ⟨_,_,_,made,cp,answer⟩ := old
    obtain ⟨j,u,alloc,wu⟩ := TemporalZoneBag.allocate live z
      (n:=a.civil.ns z) made.created.1
    obtain ⟨v,copy,uv⟩ := recopy (live.later wu) (src.later wu) cp
    obtain ⟨t,result⟩ := replay_answer (j:=j) (strict:=strict)
      (live.later (World.append wu uv)) answer
    exact ⟨t,j,u,v,alloc,copy,result⟩

theorem finish_frame (old : Finish strict r k b i a x w t choice) : w.extendsHeap t := by
  cases choice with
  | invalid => exact (TemporalFutureComposition.exception old.2).extendsHeap
  | valid =>
    obtain ⟨_,_,_,made,copy,last⟩ := old
    exact World.append made.created.2.2.2.2.2.2 (World.append (copy_frame copy) (returns_frame last))

theorem call_frame (old : Call strict r k b i x a w t) : w.extendsHeap t := by
  obtain ⟨_,_,_,_,lit,_,copy,_,_,finish⟩ := old.arguments
  exact World.append (TemporalFields.retained lit).1 (World.append (copy_frame copy) (finish_frame finish))

theorem called_frame (ok : Called strict r k b i x a w t) : w.extendsHeap t :=
  call_frame (called ok)

end JsProof.Test262.TemporalZoneBagComposition
