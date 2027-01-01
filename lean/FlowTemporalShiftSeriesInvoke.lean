import FlowTemporalShiftSeriesMethod

/-!
Combine receiver, arithmetic and result allocation. The observed source is
still present in the final world and fresh allocation rules out aliasing.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShiftSeriesComposition
open Objects Objects.Temporal TemporalShiftSeries
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Live Site Realm)
open TemporalHelpers (Helper)
open TemporalTypes (Bag Part Clean Access duration durationKeys negateDuration)
open TemporalDurationString (Stored Make fresh lookup Env reserve)
open TemporalDurationTables (site Advanced step advanced)
open TemporalStringPrecision (Bound bound)
open GeneratorMeta (key ascii V)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u z h : World S} {r : Realm} {e : Env} {g f : Family}
  {x y : Payload} {a : Init} {d : Duration} {i j k l : ObjectId} {strict sub : Bool}
  {b : Base} {arg : Operand} {q : Query} {p : TemporalShiftSeries.Program} {xs : Bag} {text : Text}
  {m : Host} {loc : Locations} {name : String} {val : V} {sys : Machine S}

def invoke (strict : Bool) (m : Host) (f : Family) (e : Env) (loc : Locations)
    (q : Query) : Code S Unit :=
  seq (ensure (site f q.call.sub).target.admitted) <|
    seq (ensure (decide (q.fn.family = f))) <|
      (receiver strict m f e loc q).bind fun pair =>
        (adjust strict m f e loc q pair.1 pair.2).bind fun y =>
          (deliver strict m.base q pair.2 pair.1 y).bind fun _ => .done ()

theorem invoke_iff : Flow.Runs sys (invoke strict m f e loc q) w () z ↔
    Invoked strict m f e loc q w z := by
  rw [invoke,test_step,test_step,decide_eq_true_eq,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨admitted,helper,⟨x,i⟩,t,base,rest⟩
    have recv := receiver_iff.mp base
    obtain ⟨y,u,moved,rest⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨d,val,h,move⟩ := adjust_iff.mp moved
    obtain ⟨j,_,ret,done⟩ := Flow.Runs.bind_iff.mp rest
    cases done
    have out := deliver_iff.mp ret
    have ext := World.append (World.append (base_state recv.value).1
      (argument_state move.argument)) (World.append (conversion_preserves move.conversion)
        out.made.created.2.2.2.2.2.2)
    exact ⟨x,d,y,i,j,val,t,h,u,⟨admitted,helper,recv.base,recv.family,
      move.operand,move.valid,move.shift,out.fields⟩,recv.value,recv.lookup,
      recv.callable,move.argument,move.enter,move.brand,move.conversion,defaults _,
      out.made,out.fresh,out.source,out.output,out.binding,.fields out.output out.fields,ext⟩
  · rintro ⟨x,d,y,i,j,val,t,h,u,call⟩
    have ans := call.result
    exact ⟨ans.admitted,ans.helper,(x,i),t,receiver_iff.mpr
      ⟨call.receiver,ans.base,ans.family,call.lookup,call.callable⟩,
      Flow.Runs.bind_iff.mpr ⟨y,u,adjust_iff.mpr ⟨d,val,h,
        call.argument,ans.operand,call.enter,call.brand,ans.valid,call.conversion,ans.shift⟩,
        Flow.Runs.bind_iff.mpr ⟨j,_,deliver_iff.mpr ⟨call.create,call.fresh,call.source,
          call.output,call.binding,ans.fields⟩,.done⟩⟩⟩

theorem retained (run : TemporalWorld.Trace (invoke strict m f e loc q) w () z) :
    w.extendsHeap z ∧ ∃ x d y i j, Answer f e q x d y ∧ i ≠ j ∧
      Stored m.base z i x ∧ Stored m.base z j y ∧ ResultBound strict q.result j := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h⟩ := invoke_iff.mp (TemporalWorld.trace_iff.mp run)
  exact ⟨h.extension,_,_,_,_,_,h.result,h.fresh,h.source,h.output,h.binding⟩

end JsProof.Test262.TemporalShiftSeriesComposition
