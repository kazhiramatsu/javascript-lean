import Test262StringBracedLiteral

/-! Both actual and expected expressions run before SameValue. The
direct eval trace records each literal independently of its assertion.
Failure is a syntax error only for the prescribed malformed envelope. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 3100000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringBraced
open Objects
open Values (Text Number Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter)
open PrimitiveHome (key)
open Objects.Compound.Power (Engine Inputs ExactAt)
open Assign (indexKey lengthKey)
open StringPointBulk (initial Names installed mathId powId)

inductive Command where
  | same (actual : Form) (expected : List Term)
  | syntaxError (bad : Fault)
  deriving Repr, Lean.ToExpr

def accepts : Command → Bool
  | .same left right =>
    match cooked left,run [] right with
    | some s,some t => decide (s = t)
    | _,_ => false
  | .syntaxError bad => bad.invalid

inductive Evaluates : List Char → Option Text → Prop where
  | success : CodePoint ds cp →
      Evaluates ('"' :: escaped ds ++ ['"']) (some (Text.encode cp))
  | syntaxError (bad : Fault) : bad.SyntaxError → Evaluates ('"' :: bad.tail) none

abbrev Request := List Char × Option Text

def trace : Command → List Request
  | .same (.generated ds) _ => [(input ['"'] ['"'] width ds,cooked (.generated ds))]
  | .syntaxError bad => [('"' :: bad.tail,none)]
  | _ => []

inductive Result (engine : Engine) : Command → Prop where
  | same : Cooked engine left s → Ran [] right s → Result engine (.same left right)
  | syntaxError {bad : Fault} : bad.SyntaxError → Result engine (.syntaxError bad)

inductive Calls : List Request → Prop where
  | done : Calls []
  | more : Evaluates src outcome → Calls rest → Calls ((src,outcome)::rest)

theorem observed (ok : accepts cmd = true) (exact : ExactAt engine 2 24) :
    Result engine cmd ∧ ∀ calls, Calls calls → Calls (trace cmd ++ calls) := by
  cases cmd with
  | same left right =>
    rw [accepts] at ok
    cases a : cooked left with
    | none => rw [a] at ok; cases ok
    | some s =>
      cases b : run [] right with
      | none => rw [a,b] at ok; cases ok
      | some t =>
        rw [a,b] at ok
        have same : s = t := of_decide_eq_true ok
        cases same
        have read := cooked_form a exact
        refine ⟨.same read (ran b),?_⟩
        intro calls suffix
        cases read with
        | quoted | template => exact suffix
        | generated found =>
          rw [trace,a]
          exact .more (.success found.2.2) suffix
  | syntaxError bad =>
    have failed := invalid (x := bad) ok
    exact ⟨.syntaxError failed,fun _ tail => .more (.syntaxError bad failed) tail⟩

def all : List Command → Bool
  | [] => true
  | cmd :: cs => accepts cmd && all cs

inductive Executed (engine : Engine) : List Command → Prop where
  | done : Executed engine []
  | more : Result engine cmd → Executed engine cs → Executed engine (cmd :: cs)

theorem executed (ok : all cs = true) (exact : ExactAt engine 2 24) :
    Executed engine cs ∧ Calls (cs.flatMap trace) := by
  induction cs with
  | nil => exact ⟨.done,.done⟩
  | cons cmd cs ih =>
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨step,prepend⟩ := observed one exact
    obtain ⟨body,calls⟩ := ih rest
    exact ⟨.more step body,prepend _ calls⟩

end JsProof.Test262.StringBraced
