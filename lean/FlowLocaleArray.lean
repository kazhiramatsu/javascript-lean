import FlowLocaleSchedule

/-! Run a counted scan against the length returned by preparation.
Preparation failure performs no visits. Ordinary join uses its own
delimiter conversion before entering this loop. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.LocaleSchedule
open Objects (Heap)
open Values (Text)
open Objects.ArrayJoin (Visits)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
  {h t : Heap S} {acc sep : Text} {out : Objects.Completion Text}
  {p : Objects.ArrayJoin.Plan} {k work fuel : Nat}
open Objects.ArrayJoin (Executes)
open ObjectEffect (Code)
variable {m : JoinSchedule.Methods S Q R} {ops : Objects.ArrayJoin.Ops S}
  {receiver separator : Objects.Value}

def finish (m : JoinSchedule.Methods S Q R) :
    Objects.Completion Objects.ArrayJoin.Plan → Counted S Q R
  | .normal p => scan m p 0 [] p.length
  | .throwValue err => .done (.throwValue err,0)
  | .typeError => .done (.typeError,0)

def join (m : JoinSchedule.Methods S Q R) (receiver separator : Objects.Value) : Counted S Q R :=
  (JoinSchedule.prepare m receiver separator).bind (finish m)

theorem join_iff (ok : JoinSchedule.Models sys m ops) :
    Runs sys (join m receiver separator) h (out,work) t ↔
      Executes ops h receiver separator (out,t) work := by
  rw [join,Runs.bind_iff]
  constructor
  · rintro ⟨r,u,first,tail⟩
    have got := (JoinSchedule.prepare_iff ok _ _).mp first
    cases r with
    | typeError => cases tail; exact .typeError got
    | throwValue => cases tail; exact .thrown got
    | normal p => exact .ready got (observed ok tail)
  · intro hit
    cases hit with
    | typeError first | thrown first =>
      exact ⟨_,_,(JoinSchedule.prepare_iff ok _ _).mpr first,.done⟩
    | ready first seen =>
      exact ⟨_,_,(JoinSchedule.prepare_iff ok _ _).mpr first,realize ok seen seen.bound⟩

theorem join_trace {e : Expansion (Heap S) Q R} (ok : JoinSchedule.Models (plain e) m ops) :
    VM.Trace e (VM.start (join m receiver separator) h) (VM.start (.done (out,work)) t) ↔
      Executes ops h receiver separator (out,t) work := VM.execution_iff.trans (join_iff ok)

end JsProof.Flow.LocaleSchedule
