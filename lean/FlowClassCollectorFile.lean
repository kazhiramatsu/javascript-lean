import FlowClassCollectorResult

/-! Keep source certification and the budgeted checker separate. Every checked trace has a trace of the same iteration budget, exit and state under the relational guards. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCollect.CollectionFlow
open Objects
open Flow.PostSchedule (schedule)
open Objects.Assign (indexKey lengthKey)
open Values (Datum Text Number)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Linear.Commands (receipt)
open RegExpMatch.AccessFlow (checked check_effect load load_effect)
open RegExpMatchOrder (Log cursor advance Recorded)
open RegExpMatchOrder.OrderFlow (logEntry log_iff)
open RegExpCursor.CursorFlow (request request_iff request_effect)
open RegExpArray (Pair guardAt)
open RegExpExecArguments (read Saw)
open RegExpArray.ArrayFlow (sample sample_effect saw_iff compareAt compare_effect compared_iff)
open Objects.PostTest (Action)
open StringScripts (World)
open StringScripts.StringFlow (Code V allocate)
variable {h t u : World} {p : Program} {q : Loop} {l : Log} {i n : Nat}
  {a : Action Exit} {why : Exit} {b : Option Nat} {s : Text} {pair : Pair}

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpCollect.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

def CheckedPass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Accepted p

theorem checked_pass {src header body a b : String} {ts : Lex.Tokens}
    {p : Program} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : RegExpScan.lexCut a b body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) : CheckedPass strict (script strict src) :=
  ⟨a,b,ts,p,lexedWith _ bind comment tokens strict,parsed,accepted_iff.mpr ok⟩

theorem includes {strict effective} (ok : CheckedPass strict effective) : Pass strict effective := by
  obtain ⟨a,b,ts,p,lex,read,why,t,run⟩ := ok
  exact ⟨a,b,ts,p,lex,read,fuel p,why,t,lifted run⟩

end JsProof.Test262.RegExpCollect.CollectionFlow
