import FlowClassRegExpInstallRule
import FlowClassRegExpModifierTest
import Test262RegExpFold

/-! Pattern and flag bytes are recovered from the old compilation
    witness. The legal alphabet here includes Unicode and UnicodeSets. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpFold.FoldFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine Confirms expectTrue)
open StringScripts (World)
open StringScripts.StringFlow (Code)
open StringFlags (Realm Scope original)
open RegExpModifier (Source canEnter ctorName proto Query accessor Case initial)
open RegExpModifier.ModifierFlow (in_alphabet pattern_ascii extract valid_string valid_options
  scopeAfter property getter_effect accept)
open RegExpContext.ContextFlow (heapCell Plan)
open RegExpMatch.AccessFlow (check_effect)
open Values (Text Datum)
open RegExpFault (Input)
open RegExpSyntax (Chars)

theorem flags_ascii {xs : Chars}
    (valid : RegExpContext.Syntax.flags (bytes "giysumv") xs = true) :
    xs.all (fun c => c.toNat < 128) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [RegExpContext.Syntax.flags,Bool.and_eq_true,Bool.and_eq_true] at valid
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨in_alphabet rfl valid.1.1,ih valid.2⟩

theorem compile_iff {x p} : compile x = some p ↔ Decoded x p := by
  refine ⟨decoded,?_⟩
  rintro ⟨⟨cs,fs,chars,opts,ok,read,alphabet,mode,global,sticky⟩,flags⟩
  have admitted := ok
  rw [admits,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at admitted
  rw [compile,← chars,← opts,extract _ (pattern_ascii admitted.1.2),
    extract _ (flags_ascii admitted.1.1.1)]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [ite_eq_left ok,read]
  dsimp only [Option.bind_some]
  rw [← alphabet,← mode,← global,← sticky,opts,← flags]
  rfl

def parseRule (pattern flags : Text) := compile ⟨pattern,some flags⟩

def createPlan := RegExpModifier.CompileFlow.instantiate parseRule

theorem create_iff {s r p i u} :
    Runs machine (createPlan s) r (p,i) u ↔ createRx r s = some (p,i,u) := by
  rw [Flow.Linear.runs_iff,createPlan,RegExpModifier.CompileFlow.instantiate_effect,createRx]
  cases canEnter r.heap s
  · exact ⟨fun no => (by cases no),fun no => (by cases no)⟩
  have same : parseRule s.x.pattern s.x.code = compile s.x := rfl
  rw [same]
  cases compile s.x with
  | none => exact ⟨fun no => (by cases no),fun no => (by cases no)⟩
  | some code =>
    cases StringFlags.create r s.x.code with
    | mk j t => constructor <;> intro eq <;> cases eq <;> rfl

end JsProof.Test262.RegExpFold.FoldFlow
