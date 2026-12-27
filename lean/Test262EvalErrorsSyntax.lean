import Test262ArgumentContext
import TestNegativeBindings

/-! Direct eval in an ordinary assertion callback. Caller strictness and
unescaped directives in the enclosing Script and callback are independent
of directives in the argument. Invalidity needs positive syntax evidence. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.EvalErrors
open Values Negative DescriptorScripts

structure Program where
  outerDirective : Bool
  callbackDirective : Bool
  text : Text
  follow : Option String
  deriving Repr, Lean.ToExpr

def Program.caller (p : Program) (strict : Bool) : Bool :=
  strict || p.outerDirective || p.callbackDirective

def Program.input (p : Program) : List Char := p.text.map Char.ofNat

def assignment (word : String) : Targets.Target :=
  if Names.restricted word then .atom .restricted else .atom .name

inductive Rule where
  | binding (q : Bindings.Observation)
  | writes (inStrict : Bool) (x : String)
  | withStatement
  deriving Repr

def Rule.Permitted (strict : Bool) : Rule → Prop
  | .binding q => Bindings.Allowed strict q
  | .writes localMode x =>
    Targets.Permitted (strict || localMode) (.assign .ordinary) (assignment x)
  | .withStatement => strict = false

def Rule.allowed (strict : Bool) : Rule → Bool
  | .binding q => Bindings.allowed strict q
  | .writes localMode x => !Targets.invalid (strict || localMode) (.assign .ordinary) (assignment x)
  | .withStatement => !strict

theorem Rule.Permitted.valid {strict : Bool} {q : Rule} (ok : Rule.Permitted strict q) :
    Rule.allowed strict q = true := by
  cases q with
  | binding _ => exact Bindings.Allowed.checked ok
  | writes mode x => rw [Rule.allowed,Targets.Permitted.valid ok]; rfl
  | withStatement => rw [Rule.allowed,show strict = false from ok]; rfl

abbrev Facts := List Rule

def first (strict : Bool) : Facts → Option Rule
  | [] => none
  | q :: qs => if q.allowed strict then first strict qs else some q

theorem first_bad {strict : Bool} {qs : Facts} {q : Rule} (found : first strict qs = some q) :
    q ∈ qs ∧ ¬Rule.Permitted strict q := by
  induction qs with
  | nil => cases found
  | cons a as' ih =>
    unfold first at found
    split at found
    · have bad := ih found
      exact ⟨.tail _ bad.1,bad.2⟩
    · rename_i bad
      cases found
      exact ⟨.head _,fun ok => bad ok.valid⟩

end JsProof.Test262.EvalErrors
