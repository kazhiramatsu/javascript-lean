import FlowClassMatchSnapshotCheck

/-! Both script interfaces retain the original tokenization and parse. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatchSnapshot.SnapshotFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Linear (machine effect sequence isolate expectTrue Confirms)
open RegExpContext.ContextFlow (Plan heapCell allocate_effect)
open RegExpMatch (Site Literal regular literalId)
open RegExpMatch.SpeciesFlow (Handler Handles startWith start_with register register_effect
  record record_result set_effect snapshot SetsUp Returned returned_iff)
open RegExpMatchAll (Matcher)
open StringScripts (World)
open StringScripts.StringFlow (Code V allocate tick tick_effect)
open RegExpExec (lastKey)
open RegExpMatchReject (put)
variable {p : Program} {x : Literal} {b : Body} {h t : World} {d : Datum}
  {a : Action} {q : RegExpMatchAll.Result}
open RegExpSteps.StepFlow (Sequence Schedule comparePlan flexible_iff exact_iff)
variable {pads : Schedule} {exactIds : Bool} {site : Site Body}

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpMatchScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpMatchSnapshot.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

def CheckedPass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpMatchScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Checked p

theorem checked_iff {strict effective} :
    CheckedPass strict effective ↔
      ∃ a b ts p, LexedWith (RegExpMatchScan.lexCut a b) strict effective ts ∧
        parse ts = some p ∧ check p = true := by
  constructor
  · rintro ⟨a,b,ts,p,l,r,w⟩
    exact ⟨a,b,ts,p,l,r,check_iff.mp w⟩
  rintro ⟨a,b,ts,p,l,r,w⟩
  exact ⟨a,b,ts,p,l,r,check_iff.mpr w⟩

theorem CheckedPass.pass {strict effective}
    (ok : CheckedPass strict effective) : Pass strict effective := by
  obtain ⟨a,b,ts,p,l,r,w⟩ := ok
  exact ⟨a,b,ts,p,l,r,w.complete⟩

theorem checked_pass {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : RegExpMatchScan.lexCut a b body = .ok ts) (read : parse ts = some program)
    (ok : check program = true) : CheckedPass strict (script strict src) :=
  checked_iff.mpr ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,read,ok⟩

end JsProof.Test262.RegExpMatchSnapshot.SnapshotFlow
