import FlowClassRegExpReadRule
import FlowLinearIsolate
import Test262RegExpTemplate

/-! Use the shared RegExp constructor schedule with the named-pattern parser.
    A raw receiver is allocated before conversion. A Set writes lastIndex. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpTemplate.TemplateFlow
open Objects
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.Linear (effect sequence machine fetch expectTrue Confirms isolate)
open Values (Text)
open StringScripts (State World)
open StringScripts.StringFlow (V Code OutcomeCode fire fires allocate)
open RegExpMatch.AccessFlow (check_effect checked resolves assign)
open RegExpModifier.ModifierFlow (write_effect pending)
open RegExpModifier.CompileFlow (beginSyntax begin_effect)

def input (direct : Bool) (s f : Text) : RegExpModifier.Source :=
  ⟨⟨s,some f⟩,!direct⟩

def instantiate (direct : Bool) (s f : Text) : Code Frame :=
  (beginSyntax RegExpLabel.compile {} (input direct s f)).bind fun (p,i) =>
    (assign i RegExpExec.lastKey RegExpConstructor.zero).bind fun _ => .done ⟨i,s,f,p⟩

theorem permitted (direct s f h) :
    RegExpModifier.canEnter h (input direct s f) =
      (RegExpMatch.resolve h (path direct) && Strings.allowed s && Strings.allowed f) := by
  have assoc : ∀ a b c d : Bool, ((a && b) && (c && d)) = ((a && (b && true)) && c && d) := by
    intro a b c d
    cases a <;> cases b <;> cases c <;> rfl
  cases direct
  · exact assoc (globalRef.check h) (baseRef.check h) (Strings.allowed s) (Strings.allowed f)
  · exact assoc true (baseRef.check h) (Strings.allowed s) (Strings.allowed f)

theorem created_effect (direct s f h) :
    effect (instantiate direct s f) h = create direct s f h := by
  rw [instantiate,sequence,begin_effect,permitted,create]
  cases RegExpMatch.resolve h (path direct) && Strings.allowed s && Strings.allowed f
  · rfl
  rw [ite_eq_left rfl,ite_eq_left rfl]
  change ((RegExpLabel.compile s f).map _ >>= _) = (RegExpLabel.compile s f >>= _)
  cases RegExpLabel.compile s f with
  | none => rfl
  | some p =>
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,write_effect]
    rfl

end JsProof.Test262.RegExpTemplate.TemplateFlow
