import FlowClassCollectorRecord

/-! Resolve the callee before reading capture zero. In either mode use the heap returned by the read. -/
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

def appendPlan (bounded : Bool) (l : Log) (i : ObjectId) : Code Unit :=
  (RegExpMatch.AccessFlow.check l.lookup).bind fun _ =>
    (load i RegExpExec.zeroKey).bind fun
    | .primitive (.text s) => if bounded then logEntry l s else logResult l s
    | _ => .blocked "expected text in capture zero"

theorem append_effect (l i h) :
    effect (appendPlan true l i) h = (append l h i).map receipt := by
  rw [appendPlan,(check_effect ..).thenDo,append]
  cases l.lookup.check h with
  | false => rfl
  | true =>
    rw [ite_eq_left rfl,ite_eq_left rfl,sequence,load_effect]
    rcases StringMutation.read h i RegExpExec.zeroKey with _|⟨((_|_|_|_|_|s)|_|_),t⟩ <;> try rfl
    exact RegExpMatchOrder.OrderFlow.log_effect ..

theorem append_iff :
    Runs machine (appendPlan false l i) h () t ↔ Appended l h i t := by
  rw [appendPlan,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,look,rest⟩
    obtain ⟨found,rfl⟩ := (check_effect ..).run.mp look
    obtain ⟨v,u,read,tail⟩ := Runs.bind_iff.mp rest
    rcases v with (_|_|_|_|_|s)|_|_ <;> try solve | cases tail
    rw [Flow.Linear.runs_iff,load_effect] at read
    have same := RegExpExecReuse.preserved read
    subst u
    have event := log_result_iff.mp tail
    exact ⟨checked.mp found,⟨s,StringMutation.read_iff.mp read,event⟩,event.length⟩
  rintro ⟨look,⟨x,got,event⟩,_⟩
  refine ⟨(),h,(check_effect ..).run.mpr ⟨checked.mpr look,rfl⟩,
    Runs.bind_iff.mpr ⟨.primitive (.text x),h,?_,log_result_iff.mpr event⟩⟩
  rw [Flow.Linear.runs_iff,load_effect]
  exact StringMutation.read_iff.mpr got

end JsProof.Test262.RegExpCollect.CollectionFlow
