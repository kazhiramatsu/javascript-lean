import FlowTemporalDurationStringAddress

/-!
For arbitrary legacy environments, witnesses of a stored value may point to
different objects. All such objects are plain, initially empty, and have the
same prototype. Their method path and brand check therefore agree. In a
comparison only the payload is copied and the source address is not returned.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationStringComposition
open Objects Objects.Temporal
open Values (Text Number)
open GeneratorMeta (key V)
open TemporalInvalid (Realm Site)
open TemporalConstruct (Input Literal)
open TemporalHelpers (Helper)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
open TemporalShiftSeriesComposition (make make_iff stored stored_iff verify verify_iff Frame
  combine stationary allocation_frame)
variable {S : Type} {sys : Machine S} {r : Realm} {s : Site} {w t u z h : World S}
  {f : Family} {i j a b : ObjectId} {x y : Payload} {d : Duration} {value : V}
  {strict helper sub first : Bool} {text : Text} {n : Int} {name : String}
open TemporalDurationString (Argument Call Query Statement Make Stored Ambient Expect Observed
  Converted Invocation Epoch Left Compared Env fresh reserve Answer Runs Locals)
variable {expected : Expect} {result : TemporalDurationString.Result} {e : Env}
  {p : TemporalDurationString.Program} {q : Query} {arg : Argument} {op : Call}
open TemporalShiftSeries (Locations put)
variable {loc : Locations} {flag : Bool} {items rest : List Statement}

open TemporalInvalid (MemberLookup Enters)
open TemporalDurationGraphComposition (converted)

private theorem read_any {k : Option Descriptor}
    (read : Objects.Read TemporalWorld.refuse w.heap (.object i) k
      (.normal (.object a),w.heap)) (call : Calls S) :
    Objects.Read call w.heap (.object j) k (.normal (.object a),w.heap) := by
  cases read
  exact .data

theorem same_lookup (left : Stored r w i x) (right : Stored r w j x)
    (member : MemberLookup r s w i) : MemberLookup r s w j := by
  obtain ⟨hit,path,read⟩ := member TemporalWorld.refuse
  intro call
  refine ⟨hit,?_,read_any read call⟩
  cases path with
  | own node present =>
    cases Option.some.inj (node.symm.trans left.node)
    cases present
  | missing node _ missing =>
    cases Option.some.inj (node.symm.trans left.node)
    cases missing
  | parent node absent proto rest =>
    cases Option.some.inj (node.symm.trans left.node)
    exact .parent right.node absent proto rest

theorem same_gate {args : List V} (left : Stored r w i x) (right : Stored r w j x)
    (gate : Enters s w i args) : Enters s w j args := by
  have passed : w.slots i s.family = true := by
    have run := gate Unit (fun _ _ h => some (.normal (),h))
    cases hit : w.slots i s.family
    · rw [enter,Gate.allows,carries,hit] at run
      cases run
    · rfl
  rw [World.slots,left.slot] at passed
  have brand : w.slots j s.family = true := by
    rw [World.slots,right.slot]
    exact passed
  exact fun _ k => accepted brand _ _ k

theorem same_comparison (other : Stored r w j (.duration d))
    (trial : Compared r first value (.object i) d w t) :
    Compared r first value (.object j) d w t := by
  obtain ⟨a,b,u,one,two,left,right,separate⟩ := trial
  refine ⟨a,b,u,?_,?_,left,right,separate⟩
  · cases first
    · exact .copy rfl other (converted one)
    · exact one
  · cases first
    · exact two
    · exact .copy rfl (other.keep (allocation_frame (converted one)).2.extendsHeap) (converted two)

end JsProof.Test262.TemporalDurationStringComposition
