import Test262HTMLDDANullishEval
import Test262HTMLDDANullishEffects
import Test262HTMLDDANullishOptional

/-! Independent segments share three freshly declared helpers. No direct
eval string has a name or binding, and no object created in a loop escapes. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.HTMLDDANullish
open Objects
open HTMLDDAGetMethod (tag slot)

inductive Program where
  | helpers
  | basics (body : List Basic) (limit : Nat)
  | probes (operations : List Probe) (last : Option Basic)
  | effects (result : Values.Text) (cs : List Count)
  | evals (xs : List EvalCall)
  | optionalChains (xs : List Chain)
  deriving Lean.ToExpr, Repr

def Program.calls : Program → List EvalCall
  | .evals xs => xs
  | _ => []

def events : HTMLDDAGetMethod.Trace := [.getter objValue,.getter objValue]
def check : Program → Bool
  | .helpers => true
  | .basics body limit => decide (0 < limit ∧ limit ≤ 2^53) && body.all passes
  | .probes ps last => ps.all probe && last.all passes
  | .effects result cs => (steps result counters cs).any (fun t => decide (t.extra = events))
  | .evals calls => calls.all runCall
  | .optionalChains xs => xs.all checksChain

def Verified : Program → Prop
  | .helpers => ∀ call, runCall call = true ↔ EvalResult call
  | .basics body limit => 0 < limit ∧ Repeated body limit 0 ∧
      HTMLDDA.truth slot tag = false ∧ ∀ rhs, basicValue rhs .host = some (GeneratorMeta.str "undefined")
  | .probes ps last => (∀ p ∈ ps, Observed p) ∧ (∀ v, last = some v → Holds v)
  | .effects result cs => ∃ t, Checks result counters cs t ∧ t.extra = events
  | .evals calls => ∀ c ∈ calls, EvalResult c
  | .optionalChains xs => ∀ c ∈ xs, ChainResult c

theorem each {α} {f : α → Bool} {P : α → Prop}
    (sound : ∀ {x}, f x = true → P x) {xs : List α} (ok : xs.all f = true) :
    ∀ x ∈ xs, P x := by
  induction xs with
  | nil => intro x mem; cases mem
  | cons y ys ih =>
    rw [List.all_cons] at ok
    intro x mem
    cases mem with
    | head => exact sound (Bool.and_eq_true_iff.mp ok).1
    | tail _ more => exact ih (Bool.and_eq_true_iff.mp ok).2 _ more

theorem verified {p} (ok : check p = true) : Verified p := by
  cases p with
  | helpers => exact eval_iff
  | basics body limit =>
    obtain ⟨bound,ran⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨positive,safe⟩ := of_decide_eq_true bound
    exact ⟨positive,repeated safe (each holds ran) (Nat.zero_add limit),rfl,fun v => (host_result v).2⟩
  | probes ps last =>
    obtain ⟨ran,ended⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨each observed ran,?_⟩
    intro v hit
    subst last
    exact holds ended
  | effects result cs =>
    rw [check] at ok
    cases ran : steps result counters cs with
    | none => rw [ran] at ok; cases ok
    | some t => rw [ran] at ok; exact ⟨t,steps_checked ran,of_decide_eq_true ok⟩
  | evals calls => exact each (fun {c} => (eval_iff c).mp) (show calls.all runCall = true from ok)
  | optionalChains xs => exact each chain_result (show xs.all checksChain = true from ok)

theorem calls {p} (valid : Verified p) : ∀ c ∈ p.calls, EvalResult c := by
  cases p with
  | evals => exact valid
  | _ => intro c mem; cases mem

end JsProof.Test262.HTMLDDANullish
