import JModelIteratorConcatExecute

/-!
The witness contains one resulting state for every statement, including expected exceptions. Splitting a trace recovers the intermediate state, pending inputs and event prefix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ConcatClient
open Test262 Objects
open GeneratorMeta (V)
open IteratorPlan (Binding staticRead)
open IteratorTrace (Memory Response data root setLocal localValue helperProto reserve)
open IteratorBox.Driver (Actions core byRequest property)
open IteratorConcat (Session Query Command Destiny Target)
open Iteration.Helper (Request phase)
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch
  isolate isolate_eq update update_eq)

variable {s t : IteratorConcat.State} {xs ys : List Command}
  {log : List IteratorConcat.State} {p : IteratorConcat.Program}

def Executed (s : IteratorConcat.State) (xs : List Command)
    (log : List IteratorConcat.State) (t : IteratorConcat.State) :=
  Ends (Flow.Events.compile event xs) s log t

theorem length (ran : Executed s xs log t) : log.length = xs.length :=
  Flow.Events.length (relation.mp ran)

theorem append :
    Executed s (xs ++ ys) log t ↔
      ∃ first mid last, Executed s xs first mid ∧ Executed mid ys last t ∧ log = first ++ last :=
  Flow.Events.trace_append

theorem steps_iff : (∃ log, Executed s xs log t) ↔ IteratorConcat.Steps s xs t := by
  constructor
  · rintro ⟨log,ran⟩
    induction xs generalizing s log with
    | nil =>
      have last := relation.mp ran
      cases last
      exact .nil
    | cons c xs ih =>
      obtain ⟨_,_,_,one,rest,rfl⟩ := Flow.Events.cons.mp (relation.mp ran)
      obtain ⟨step,rfl⟩ := event_iff.mp (relation.mpr one)
      exact .next step (ih _ (relation.mpr rest))
  · intro ran
    induction ran with
    | nil => exact ⟨[],relation.mpr .done⟩
    | @next _ mid _ _ _ one _ ih =>
      obtain ⟨tail,rest⟩ := ih
      exact ⟨mid :: tail,relation.mpr (Flow.Events.cons.mpr
        ⟨_,_,_,relation.mp (event_iff.mpr ⟨one,rfl⟩),relation.mp rest,rfl⟩)⟩

def Complete (p : IteratorConcat.Program) := ∃ t log, Executed {} p.body log t

theorem accepted : p.both = true ↔ Complete p := by
  rw [IteratorConcat.check_iff,Complete]
  exact exists_congr fun _ => steps_iff.symm

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String} {strict : Bool} :
    IteratorConcat.Pass strict src ↔
    Accepted sys w IteratorConcat.lexAll IteratorConcat.parse strict src Complete := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,z,lex,read,ran⟩
    exact ⟨ts,p,lex,read,z,steps_iff.mpr ran⟩
  · rintro ⟨ts,p,lex,read,z,ran⟩
    exact ⟨ts,p,z,lex,read,steps_iff.mp ran⟩

end JsProof.JSCert.Registered.ConcatClient
