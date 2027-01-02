import FlowClassRegExpCloneIterator
import FlowClassRegExpCloneMethods
import FlowClassRegExpCustomCall

/-! Dispatch by actual constructor identity. A site may have both a
    native constructor and a separately installed replacement. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatch.SpeciesFlow
open Objects
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.Linear (machine effect sequence fetch insist expectTrue Confirms)
open StringScripts (State World proto)
open StringScripts.StringFlow (V Code OutcomeCode fire fires allocate)
open StringFlags.FlagFlow (constructorTable constructor_models supplied supplied_models)
open AccessFlow (path path_effect resolves assign assign_effect)
open RegExpMatchAll (Matcher)
open Values (Text)
variable {A : Type} {call : Handler A} {eval : Callback A}

def Handles (call : Handler A) (eval : Callback A) : Prop :=
  ∀ b self args, Implements machine (call b self args) (fun h => eval b h self args)

def defaultCtor (scope : StringFlags.Scope) (p : Option Pattern) (c i : ObjectId)
    (f : Text) : OutcomeCode Matcher :=
  if c = StringMatchIterator.ctor then
    Flow.PatternConstruction.clone (constructorTable scope) (nativeOps scope i p) i f
  else .blocked "no matching constructor"

theorem default_iff (scope p c i f) :
    Implements machine (defaultCtor scope p c i f) (fun h => native scope p h c i f) := by
  intro h out t
  dsimp only [defaultCtor,native]
  by_cases same : c = StringMatchIterator.ctor
  · rw [ite_eq_left same,ite_eq_left same]
    exact Flow.PatternConstruction.clone_iff
      (ops := nativeOps scope i p) (constructor_models scope _ _) i f
  rw [ite_eq_right same,ite_eq_right same]
  exact Implements.blocked _

def dispatch (s : Site A) (call : Handler A) (c i : ObjectId) (f : Text) :=
  match s.extra with
  | some (fn,b) =>
    if c = fn then invoke fn b call i f else defaultCtor s.realm.scope s.pattern c i f
  | none => defaultCtor s.realm.scope s.pattern c i f

theorem dispatch_iff (ok : Handles call eval) (s c i f) :
    Implements machine (dispatch s call c i f) (fun h => s.dispatch eval h c i f) := by
  intro h out t
  dsimp only [dispatch,Site.dispatch]
  cases s.extra with
  | none => exact default_iff ..
  | some pair =>
    obtain ⟨fn,b⟩ := pair
    dsimp only
    by_cases same : c = fn
    · rw [ite_eq_left same,ite_eq_left same]
      exact invoke_iff (eval := eval) ok fn b i f
    rw [ite_eq_right same,ite_eq_right same]
    exact default_iff ..

def methods (s : Site A) (call : Handler A) := supplied s.realm.scope (dispatch s call)

theorem models (ok : Handles call eval) (s : Site A) :
    Flow.PatternClone.Models machine (methods s call) (s.ops eval) :=
  supplied_models (invoke := s.dispatch eval) (dispatch_iff ok s)

end JsProof.Test262.RegExpMatch.SpeciesFlow
