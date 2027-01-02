import FlowClassStringPatternMatchRun

/-! The trace certified from the parser and acceptance bit uses the
    canonical heap. The weaker observation theorem remains available
    on its original domain, including empty abstract operation lists. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternMatch.MatchFlow
open Objects
open Flow.Linear (machine effect sequence expectTrue Confirms)
open StringScripts.StringFlow (Code)
open StringScripts (World)
open StringPatternValues
open StringPatternValues.ValueFlow (table table_effect commands rows_iff run_exact)
open Values (Text Datum)

theorem empty_boundary :
    Complete ⟨none,[],[]⟩ ∧ ¬ ∃ t, Trace ⟨none,[],[]⟩ t := by
  refine ⟨complete_iff.mpr ⟨_,_,_,.direct,.done⟩,?_⟩
  intro ran
  have impossible : false = true := check_iff.mp ran
  cases impossible

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringPatternMatch.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

def CheckedPass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p t, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Trace p t

theorem checked_iff {strict effective} :
    CheckedPass strict effective ↔
      ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
        parse ts = some p ∧ check p = true := by
  constructor
  · rintro ⟨a,b,ts,p,t,l,r,w⟩
    exact ⟨a,b,ts,p,l,r,check_iff.mp ⟨t,w⟩⟩
  rintro ⟨a,b,ts,p,l,r,w⟩
  obtain ⟨t,trace⟩ := check_iff.mpr w
  exact ⟨a,b,ts,p,t,l,r,trace⟩

theorem CheckedPass.pass {strict effective}
    (ok : CheckedPass strict effective) : Pass strict effective := by
  obtain ⟨a,b,ts,p,l,r,w⟩ := checked_iff.mp ok
  exact pass_iff.mpr ⟨a,b,ts,p,l,r,verified w⟩

theorem checked_pass {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : RegExpScan.lexCut a b body = .ok ts) (read : parse ts = some program)
    (ok : check program = true) : CheckedPass strict (script strict src) :=
  checked_iff.mpr ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,read,ok⟩

end JsProof.Test262.StringPatternMatch.MatchFlow
