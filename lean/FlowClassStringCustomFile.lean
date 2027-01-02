import FlowClassStringCustomTrace

/-! Both source certificates require the exact allocation plan. Certificates can be recovered from either the relational theorem or the checked execution. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCustom.CustomFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine insist expectTrue Confirms)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (V fire fires)
open StringOverride (Declared declare)
open StringOverride.OverrideFlow (allocate allocate_iff)
open StringFactory (keys)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringCreationScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringCustom.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

def CheckedPass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringCreationScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ check p = true ∧ Complete p

theorem includes {strict effective} : CheckedPass strict effective → Pass strict effective :=
  fun ⟨a,b,ts,p,l,r,_,w⟩ => ⟨a,b,ts,p,l,r,w⟩

theorem checked_pass_iff {strict effective} :
    CheckedPass strict effective ↔ StringCustom.Pass strict effective :=
  ⟨fun hit => pass_iff.mp (includes hit),
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,check_iff.mpr w,complete_iff.mpr w⟩⟩

theorem checked_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : StringCreationScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) : CheckedPass strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,ok,accepted_iff.mpr ok⟩

end JsProof.Test262.StringCustom.CustomFlow
