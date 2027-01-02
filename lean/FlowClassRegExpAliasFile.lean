import FlowClassRegExpAliasRun

/-! Complete observational semantics and the stronger optional layout checks. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCompileAlias.AliasFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Recompile (Same storage)
open StringScripts.StringFlow (V fire fires)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpMatch.AccessFlow (checked)
open RegExpRecompile (Machine method optional)
open RegExpRecompile.ChangeFlow (Plan Policy Schedule Session)
variable {m n t : Machine}
open RegExpRecompile.ChangeFlow (read_iff argumentPlan argument_iff argument_again
  apply_iff call_iff respects build build_iff build_again command_iff command_again follows)

abbrev ScriptTrace (policy : Policy) (p : Program) (t : Machine) := (session p).Trace policy t

theorem exact_iff {p} : ScriptTrace .checked p t ↔ dispatch p = some t := by
  rw [ScriptTrace,Session.exact_iff,dispatch,Option.bind_eq_bind,Assign.bind_some_iff]
  exact ⟨fun ⟨_,_,ready,ran⟩ => ⟨_,reserves_iff.mp ready,ran⟩,
    fun ⟨_,ready,ran⟩ => ⟨(),_,reserves_iff.mpr ready,ran⟩⟩

theorem check_iff {p} : (∃ t, ScriptTrace .checked p t) ↔ check p = true :=
  Session.checked_iff (s := session p) (dispatch := dispatch p) exact_iff

def Complete (p : Program) := ∃ t, ScriptTrace .observed p t

theorem complete_iff {p} : Complete p ↔ Verified p :=
  (Session.complete_iff (s := session p)).trans
    ⟨fun ⟨_,_,_,ready,ran⟩ => ⟨_,_,ready,ran⟩,
     fun ⟨_,_,ready,ran⟩ => ⟨(),_,_,ready,ran⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpUnicodeScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpCompileAlias.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

def CheckedPass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p t, LexedWith (RegExpUnicodeScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ ScriptTrace .checked p t

theorem checked_iff {strict effective} :
    CheckedPass strict effective ↔
      ∃ a b ts p, LexedWith (RegExpUnicodeScan.lexCut a b) strict effective ts ∧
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
    (tokens : RegExpUnicodeScan.lexCut a b body = .ok ts) (read : parse ts = some program)
    (ok : check program = true) : CheckedPass strict (script strict src) :=
  checked_iff.mpr ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,read,ok⟩

end JsProof.Test262.RegExpCompileAlias.AliasFlow
