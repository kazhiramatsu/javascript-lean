import FlowClassStringFlagPrepare

/-! The assertion re-reads the thrown value's constructor in the
    post-call heap. A primitive throw is not an accepted harness error. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringFlags.FlagFlow
open Objects
open Flow.Linear (effect sequence machine fetch expectTrue Confirms)
open RegExpContext.ContextFlow (Plan heapCell allocate allocate_effect)
open StringScripts (World State Expected)
open StringScripts.StringFlow (Code V)
open Strings.Protocol (Input)

def constructor (i : ObjectId) : RegExpMatch.Lookup :=
  ⟨i,PrimitiveHome.key "constructor",.object 5⟩

def expect : Expected → Objects.Completion (Option V) → Code Unit
  | .harness,.throwValue (.object i) => RegExpMatch.AccessFlow.check (constructor i)
  | .typeError,.typeError => .done ()
  | _,_ => .blocked "unexpected completion"

theorem expect_iff {e c h t} : Flow.Runs machine (expect e c) h () t ↔
    Observed (c,h) e ∧ t = h := by
  constructor
  · intro ran
    cases e <;> try solve | cases c <;> cases ran
    case typeError =>
      cases c <;> cases ran
      exact ⟨.error rfl,rfl⟩
    case harness =>
      rcases c with _|_|(_|i|_) <;> try solve | cases ran
      obtain ⟨ok,eq⟩ := (RegExpMatch.AccessFlow.check_effect (constructor i) h).run.mp ran
      exact ⟨.harness rfl (RegExpMatch.AccessFlow.checked.mp ok),eq⟩
  rintro ⟨seen,rfl⟩
  cases seen with
  | error eq => cases eq; exact .done
  | harness eq read =>
    cases eq
    exact (RegExpMatch.AccessFlow.check_effect (constructor _) _).run.mpr
      ⟨RegExpMatch.AccessFlow.checked.mpr read,rfl⟩

def builtin (scope : Scope) := table scope (fun fn self _ => StringScripts.StringFlow.dispatch fn self)

theorem builtin_models (scope) : Flow.StringProtocol.Models (builtin scope) (ops scope) :=
  table_models (sc := scope) (invoke := StringScripts.call) StringScripts.StringFlow.models.call

end JsProof.Test262.StringFlags.FlagFlow
