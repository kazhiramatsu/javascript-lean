import FlowClassCollectorCondition

/-! The matched path always performs its first append, including when the bound is zero. -/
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

def keepPlan (bounded : Bool) (q : Loop) (i : ObjectId) : Code (Action Exit) :=
  (appendPlan bounded q.log i).bind fun _ => guardPlan bounded q.log q.bound

theorem keep_effect (q i h) : effect (keepPlan true q i) h = keep q h i := by
  rw [keepPlan,sequence,append_effect,keep]
  cases append q.log h i with
  | none => rfl
  | some t =>
    dsimp only [Option.bind_eq_bind,Option.map_some,Option.bind_some,receipt]
    rw [guard_effect]
    cases condition q.log t q.bound <;> rfl

theorem keep_iff : Runs machine (keepPlan false q i) h a t ↔
    Appended q.log h i t ∧ Tested q.log t q.bound a := by
  rw [keepPlan,Runs.bind_iff]
  constructor
  · rintro ⟨_,u,push,check⟩
    obtain ⟨yes,rfl⟩ := guard_iff.mp check
    exact ⟨append_iff.mp push,yes⟩
  rintro ⟨push,test⟩
  exact ⟨(),t,append_iff.mpr push,guard_iff.mpr ⟨test,rfl⟩⟩

end JsProof.Test262.RegExpCollect.CollectionFlow
