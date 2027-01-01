import FlowTemporalShiftSeriesFrame

/-!
A prefix can be followed by another host-polymorphic program. It preserves
all earlier objects, the realm requirements and every still-readable local.
Terminal validation is necessary only at the end of the combined run.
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

variable {cs more : List Command} {item : Command} {state dest : Bindings}

def allocations : Command → Nat
  | .bind _ a => preparedCount a + 1
  | .assertFields q => beforeResult q + 1

def count : List Command → Nat
  | [] => 0
  | item::tail => allocations item + count tail

theorem action_frame (ok : Action strict m f e loc w t dest item) :
    Frame w t (allocations item) ∧
      (Locals m w e loc → Locals m t dest.1 dest.2) := by
  cases item with
  | bind =>
    obtain ⟨_,_,_,made,_,rfl⟩ := ok
    exact ⟨(created_frame made).2,fun bound => (bound.keep made.ext).push _ made.held⟩
  | assertFields =>
    obtain ⟨_,reserved,call,rfl⟩ := ok
    have frame := (call_frame call).1
    exact ⟨frame,fun bound => (bound.keep frame.extendsHeap).used reserved⟩

theorem post (steps : Segment strict m f state cs w dest z) :
    Frame w z (count cs) ∧
      (Locals m w state.1 state.2 → Locals m z dest.1 dest.2) ∧
      (Context m f w → Context m f z) := by
  induction cs generalizing state w with
  | nil =>
    cases TemporalWorld.trace_iff.mp steps
    exact ⟨stationary _,id,id⟩
  | cons item cs ih =>
    rw [Segment,compile,TemporalWorld.bind_iff] at steps
    obtain ⟨_,_,first,tail⟩ := steps
    obtain ⟨one,locals⟩ := action_frame (instruction_iff.mp (TemporalWorld.trace_iff.mp first))
    obtain ⟨rest,more,_⟩ := ih tail
    have frame := combine one rest
    exact ⟨frame,fun ok => more (locals ok),fun ctx => ctx.keep frame.extendsHeap⟩

theorem run_frame (run : Run strict m f w e loc cs z) : Frame w z (count cs) := by
  obtain ⟨_,steps,_⟩ := script_iff.mp (execution_iff.mpr run)
  exact (post steps).1

theorem prefix_iff (locals : Locals m w e loc) :
    Run strict m f w e loc cs z ↔ ∃ dest, Segment strict m f (e,loc) cs w dest z := by
  rw [← execution_iff,script_iff]
  exact exists_congr fun _ => ⟨And.left,fun h => ⟨h,(post h).2.1 locals⟩⟩

theorem canonical_result {seen : Bool} (strict : Bool) (ctx : Context m f w)
    (locals : Locals m w e loc) (ok : loop f e seen cs = true) :
    ∃ dest z, evaluate strict m f w e loc cs = some ((),z) ∧
      Run strict m f w e loc cs z ∧ Segment strict m f (e,loc) cs w dest z ∧
      Frame w z (count cs) ∧ Context m f z ∧ Locals m z dest.1 dest.2 := by
  obtain ⟨z,run,ext⟩ := execute strict ctx locals ok
  obtain ⟨dest,steps,after⟩ := script_iff.mp (execution_iff.mpr run)
  exact ⟨dest,z,computed.mpr run,run,steps,run_frame run,ctx.keep ext,after⟩

end JsProof.Test262.TemporalShiftSeriesComposition
