import Test262ModuleImportReaction
import Test262ModuleCoordinationSyntax

/-!
A try statement around a top-level await of import(). The host
decides what the specifier means. Whenever the import promise settles,
a successful value is discarded, or a thrown value is consumed by
the empty handler. No conclusion is drawn about a pending import.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.ModuleImportCatch
open Values
open Modules (File)
open JsProof.Test262.Runtime (Tokens)
open ModuleSourceBinding.Read (parse Parsed parsed)
open ModuleAsync.Read (take)
open ModuleImportReaction (Ready start pop)

def statement (ts : Tokens) : Option Text := do
  let ⟨.str request,_⟩ :: t ← take [.word "try",.lc,.word "await",.word "import",.lp] ts | none
  let [] ← take [.rp,.semi,.rc,.word "catch",.lp,.word "e",.rp,.lc,.rc] t | none
  return request

inductive Completion where
  | normal (value : Async.Value)
  | abrupt (value : Async.Value)
  deriving Repr

def resume : Async.Outcome → Completion
  | .fulfilled value => .normal value
  | .rejected reason => .abrupt reason

-- An empty catch produces an empty completion which TryStatement
-- updates to undefined. A normal expression preserves its value.
def handle : Completion → Completion
  | .normal value => .normal value
  | .abrupt _ => .normal (.scalar .undef)

def completes (late : Bool) (outcome : Async.Outcome) : Prop :=
  ∃ q value, start late .resume outcome = some q ∧ Ready .resume outcome q ∧
    (pop q).queue = [] ∧ handle (resume outcome) = .normal value

theorem both (late : Bool) (outcome : Async.Outcome) (ok : outcome.supported = true) :
    completes late outcome := by
  obtain ⟨q,begins,ready⟩ := ModuleImportReaction.ordered late .resume ok
  cases outcome with
  | fulfilled v => exact ⟨q,v,begins,ready,rfl,rfl⟩
  | rejected _ => exact ⟨q,.scalar .undef,begins,ready,rfl,rfl⟩

def table (f : File) : Modules.Table := [(f.name,.valid (Modules.record []))]

def check : List File → Bool
  | [f] => (parse statement f).isSome && ModuleSourceBinding.unique [f] &&
    decide (Modules.link (table f) f.name = some .ready)
  | _ => false

def Pass (files : List File) : Prop :=
  ∃ f specifier, files = [f] ∧ Parsed statement f specifier ∧
    ModuleSourceBinding.unique [f] = true ∧ Modules.Links (table f) f.name .ready ∧
    ∀ (host : Text → Async.Outcome) late, (host specifier).supported = true →
      completes late (host specifier)

theorem sound {files} (ok : check files = true) : Pass files := by
  match files with
  | [f] =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    cases found : parse statement f with
    | none => have ready := ok.1.1; rw [found] at ready; contradiction
    | some str =>
      exact ⟨f,str,rfl,parsed found,ok.1.2,Modules.link_sound ok.2,
        fun host late => both late (host str)⟩
  | [] | _::_::_ => contradiction

end JsProof.Test262.ModuleImportCatch
