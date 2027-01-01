import FlowTemporalCalendarInputBinding

/-!
A success and a caught RangeError surround the assignment. Their order
is enforced by the product state. Constructor effects cannot modify the
lexical variable and its assignment cannot discard the first result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarInputComposition
open Objects Objects.Temporal TemporalCalendarInput
open TemporalInvalid (Realm Ready text)
open TemporalTypes (Fault TypeErrorInfo)
open TemporalCalendar (Cell Row Sample)
open GeneratorMeta (V key ascii)
open Values (Text Number)
open TemporalConstruct (Input Literal)
open TemporalFuture (calendarIndex literals)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff bind_iff
  checkAt checkAt_iff path path_iff binding binding_iff)
open TemporalInvalidComposition (test_step)
open Flow (Runs)
variable {S : Type} {w t u z h : World S} {r : Realm} {p : TemporalCalendarInput.Program}
  {strict : Bool} {sys : Machine S} {i j k n m : Nat} {global : Object}
  {x y : Text} {args : List V} {f : Family} {v : Payload} {env : CalendarId.Host}
  {a : Intrinsics} {q : Route} {l d : List Literal} {arg : V} {fault : Fault}
open TemporalTextComposition (pick pick_iff)
open TemporalFutureComposition (resolve resolve_iff gate gate_iff Enters getter getter_iff)
open TopLevel (Env)
variable {e b : Env} {scriptBody : Script}


abbrev CodePair (S : Type) := Flow.Counter.Code (Env × World S) Unit

def twice (strict : Bool) (global : Object) (env : CalendarId.Host)
    (r : Realm) (a : Intrinsics) (q : Route) (i : ObjectId) (x y : Text) : CodePair S :=
  (Flow.Counter.left (install strict x)).bind fun first =>
    Flow.Counter.seq (Flow.Counter.right (visit strict global env r a q i first)) <|
      (Flow.Counter.left (reassign strict y)).bind fun second =>
        Flow.Counter.right (attempt strict global env r a q i .range second)

theorem twice_iff (ok : CalendarInput.usesISO q.method x = true) :
    Flow.Counter.Trace (twice strict global env r a q i x y) (e,w) () (b,t) ↔
      b = secondEnv e x y ∧ Run strict env r a q i w t (.again x y) := by
  rw [twice,Flow.Counter.bind_iff]
  constructor
  · rintro ⟨first,⟨e₁,u⟩,declared,tail⟩
    obtain ⟨start,rfl⟩ := Flow.Counter.left_iff.mp declared
    obtain ⟨rfl,rfl⟩ := Flow.Counter.unique (install_run strict e x) start
    obtain ⟨⟨e₂,u⟩,created,more⟩ := Flow.Counter.seq_iff.mp tail
    obtain ⟨rfl,yes⟩ := Flow.Counter.right_iff.mp created
    obtain ⟨second,⟨e₃,v⟩,changed,final⟩ := Flow.Counter.bind_iff.mp more
    obtain ⟨set,rfl⟩ := Flow.Counter.left_iff.mp changed
    obtain ⟨rfl,rfl⟩ := Flow.Counter.unique (reassign_run strict e x y) set
    obtain ⟨rfl,no⟩ := Flow.Counter.right_iff.mp final
    have got : Success strict env r a q i x w u := (success_iff.mp (trace_iff.mp yes)).2
    exact ⟨rfl,reassigned _ _ _,u,got,attempt_iff.mp (trace_iff.mp no)⟩
  · rintro ⟨rfl,_,u,yes,no⟩
    exact ⟨text x,(firstEnv e x,w),Flow.Counter.left_iff.mpr ⟨install_run strict e x,rfl⟩,
      Flow.Counter.seq_iff.mpr ⟨(firstEnv e x,u),Flow.Counter.right_iff.mpr
        ⟨rfl,trace_iff.mpr (success_iff.mpr ⟨ok,yes⟩)⟩,
      Flow.Counter.bind_iff.mpr ⟨text y,(secondEnv e x y,u),
        Flow.Counter.left_iff.mpr ⟨reassign_run strict e x y,rfl⟩,
        Flow.Counter.right_iff.mpr ⟨rfl,trace_iff.mpr (attempt_iff.mpr no)⟩⟩⟩⟩

end JsProof.Test262.TemporalCalendarInputComposition
