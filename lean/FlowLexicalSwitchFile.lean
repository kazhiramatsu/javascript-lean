import FlowLexicalSwitchScenario
import Test262LexicalSwitch

/-!
The singleton lexical switch admits both strict modes. Selection, completion
and poststore are observed for every supplied parent and initial store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LexicalSwitchComposition
open Flow.Linear
open GeneratorMeta (V)
open AnnexEvalComposition (Trace)
open LexicalInit (Chain Site Store)
open LexicalInitComposition (reserve resolve install access)
open LexicalSwitch (Decl selected entered after)
variable {p : LexicalSwitch.Program} {i : Site} {parent : Chain} {s t : Store}
  {r : TryFlow.Result V}


open LexicalSwitch (lex parse check)
variable {strict : Bool} {src : String}


def Observed (p : LexicalSwitch.Program) :=
  p.decl.valid = true ∧ ∀ i parent s, Scenario p i parent s

theorem observed_iff : Observed p ↔ LexicalSwitch.Observed p :=
  and_congr Iff.rfl (forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => scenario_iff)

theorem check_iff : check p = true ↔ Observed p := LexicalSwitch.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff : Pass strict src ↔ LexicalSwitch.Pass strict src :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl observed_iff)

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay (h : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  LexicalSwitch.replay (pass_iff.mp h)

end JsProof.Test262.LexicalSwitchComposition
