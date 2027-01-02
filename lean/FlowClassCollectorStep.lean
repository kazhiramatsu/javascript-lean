import FlowClassCollectorKeep

/-! Null exits immediately. Otherwise evaluate push and the post-test in the heap returned by exec. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCollect.CollectionFlow
open Objects
open Objects.Assign (indexKey lengthKey)
open Values (Datum Text Number)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Linear.Commands (receipt)
open RegExpMatch.AccessFlow (checked check_effect load load_effect)
open RegExpMatchOrder (Log cursor advance Recorded)
open RegExpMatchOrder.OrderFlow (logEntry log_iff)
open RegExpCursor.CursorFlow (request request_iff request_effect)
open RegExpArray (Pair)
open RegExpArray.ArrayFlow (sample sample_effect saw_iff compareAt compare_effect compared_iff)
open Objects.PostTest (Action)
open StringScripts (World)
open StringScripts.StringFlow (Code V allocate)
variable {h t u : World} {p : Program} {q : Loop} {l : Log} {i n : Nat}
  {a : Action Exit} {why : Exit} {b : Option Nat} {s : Text} {pair : Pair}

def subject (s : Text) : RegExpOperand.Operand :=
  .value (.plain (.simple (.atom (.datum (.text s)))))

def stepPlan (bounded : Bool) (q : Loop) : Code (Action Exit) :=
  (request q.receiver (subject q.input)).bind fun
  | .normal (.primitive .null) => .done (.exit .missing)
  | .normal (.object i) => keepPlan bounded q i
  | _ => .blocked "unexpected exec completion"

theorem step_effect (q h) : effect (stepPlan true q) h = step q h := by
  rw [stepPlan,sequence,request_effect,step]
  have val : (subject q.input).eval = RegExpCursor.argument q.input := rfl
  rw [val]
  rcases RegExpCursor.invoke q.receiver .exec h _ with
    _ | ⟨(((_|_|_|_|_|_)|i|_)|_|_),t⟩ <;> try rfl
  exact keep_effect ..

theorem step_iff : Runs machine (stepPlan false q) h a t ↔ Step q h a t := by
  rw [stepPlan,Runs.bind_iff]
  constructor
  · rintro ⟨status,u,run,rest⟩
    rcases status with ((_|_|_|_|_|_)|i|_)|_|_ <;> try solve | cases rest
    · cases rest; exact .missing (request_iff.mp run)
    obtain ⟨push,test⟩ := keep_iff.mp rest
    exact .matched (request_iff.mp run) push test
  intro ok
  cases ok with
  | missing hit =>
    exact ⟨.normal (.primitive .null),t,request_iff.mpr hit,.done⟩
  | matched hit push test =>
    exact ⟨.normal (.object _),_,request_iff.mpr hit,keep_iff.mpr ⟨push,test⟩⟩

theorem checked_step (done : Runs machine (stepPlan true q) h a t) :
    Runs machine (stepPlan false q) h a t :=
  step_iff.mpr (stepped ((step_effect q h).symm.trans (Flow.Linear.runs_iff.mp done)))

end JsProof.Test262.RegExpCollect.CollectionFlow
