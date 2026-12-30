import Test262RegExpBracedAssert

/-! Ordered observations and direct eval requests. The latter retain
the full host input, including every leading zero of generated source. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
namespace JsProof.Test262.RegExpBraced
open Objects
open Values (Text Number Datum)
open StringScripts (World State)
open StringFlags (Realm)
open RegExpCore (Pattern Class Member Code AnswerId)
open RegExpRawUnits (Rule code inspect Inspected inspected)
open RegExpSetSite (Literal Language Entered createRx entered)
open RegExpClassCapture (invoke Invoked invoked)
open RegExpMatch (Lookup)
open RegExpModifier (ctorName)
open RegExpLine (evalName)
open Objects.Compound.Power (Engine ExactAt)

inductive Command where
  | exec (probe : Probe)
  | syntaxError (bad : Fault)
  deriving Lean.ToExpr

def accepts : Command → Bool
  | .exec q => (step q).isSome
  | .syntaxError x => x.fails

def trace : Command → List Text
  | .exec ⟨.generated f,_,_⟩ => if f.eval then [site f.box extra] else []
  | .syntaxError bad => [bad.src]
  | _ => []

inductive Result (engine : Engine) : Command → Prop where
  | answer : Answered engine q h → Result engine (.exec q)
  | failure {bad : Fault} : bad.SyntaxError → Result engine (.syntaxError bad)

theorem observed (ok : accepts c = true) (exact : ExactAt engine 2 24) : Result engine c := by
  cases c with
  | exec q =>
    rw [accepts] at ok
    cases hit : step q with
    | none => rw [hit] at ok;cases ok
    | some h => exact .answer (answered hit exact)
  | syntaxError bad => exact .failure (rejected ok)

def all : List Command → Bool
  | [] => true
  | c :: cs => accepts c && all cs

inductive Executed (engine : Engine) : List Command → List Text → Prop where
  | done : Executed engine [] []
  | more : Result engine c → Executed engine cs calls →
      Executed engine (c :: cs) (trace c ++ calls)

theorem executed (ok : all cs = true) (exact : ExactAt engine 2 24) :
    Executed engine cs (cs.flatMap trace) := by
  induction cs with
  | nil => exact .done
  | cons c cs ih =>
    have ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
    exact .more (observed one exact) (ih rest)

end JsProof.Test262.RegExpBraced
