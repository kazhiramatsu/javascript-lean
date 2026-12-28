import Test262WithStrictCode
import Test262WithCaptureControl
import Test262LetLine

/-!
Evaluate the ordinary block under the object environment. For the false condition quantify over every possible continuation, including a failing read and a global write. The assertion branch requires exactly a SyntaxError during construction. No body of an anonymous function is invoked.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WithStrict
open WithCapture (Action State V under)
open GeneratorMeta (flag truth)
open TryFlow (condition empty value)

inductive Mode where
  | statement | rejected | strict
  deriving DecidableEq

def allowed : Mode → Bool → Bool
  | .statement,false | .rejected,false | .strict,true => true
  | _,_ => false

inductive Program where
  | block (text : Values.Text)
  | skipped (tail : LetLine.Rest)
  | dynamic (expectsError : Bool) (hasVar : Bool) (source : Values.Text) (body : Body)
  deriving Lean.ToExpr

def family : Program → Mode
  | .dynamic true .. => .rejected
  | .dynamic false .. => .strict
  | _ => .statement

def literal (u : Values.Text) : V := .primitive (.text u)

def block (u : Values.Text) := under (.object 1) (value (literal u))

theorem block_value (u) (s : State) :
    block u s = some (.normal (some (literal u)),s) :=
  WithCapture.under_object
    (r := .normal (some (literal u)))
    (t := ⟨WithEval.environment :: s.chain,s.heap⟩) rfl

def dead (a b : Action) : Action :=
  condition .undef truth (fun s => some (.ok (flag false),s))
    (BlockAbrupt.follow (under (.object 1) a) b) empty

theorem inert_arms (a b : Action) (s : State) :
    dead a b s = some (.normal (some .undef),s) :=
  TryFlow.no_else (x := flag false) rfl rfl

def initial := WithCapture.make [] []

def Observed (strict : Bool) : Program → Prop
  | .block s => ¬Prohibited strict .scope ∧
      block s initial = some (.normal (some (literal s)),initial)
  | .skipped _ => ¬Prohibited strict .scope ∧
      ∀ a b, dead a b initial = some (.normal (some .undef),initial)
  | .dynamic true _ _ b => create strict true b = .error .syntaxError
  | .dynamic false _ _ b => create strict true b =
      .ok ⟨LexicalDynamic.callable "anonymous",true,b⟩

def check : Program → Bool
  | .block _ | .skipped _ => !forbidden false .scope
  | .dynamic true _ _ b => forbidden true b
  | .dynamic false _ _ b => !forbidden true b

theorem check_iff {p strict} (mode : allowed (family p) strict = true) :
    check p = true ↔ Observed strict p := by
  cases p with
  | block text =>
    cases strict with
    | true => cases mode
    | false => exact ⟨fun _ => ⟨fun bad => Bool.false_ne_true (forbidden_iff.mpr bad),
        block_value ..⟩,fun _ => rfl⟩
  | skipped part =>
    cases strict with
    | true => cases mode
    | false => exact ⟨fun _ => ⟨fun bad => Bool.false_ne_true (forbidden_iff.mpr bad),
        fun a b => inert_arms a b _⟩,fun _ => rfl⟩
  | dynamic catches bind text b =>
    cases catches
    · rw [check,Observed,created,← forbidden_iff]
      cases forbidden true b
      · exact ⟨fun _ => ⟨Bool.false_ne_true,rfl⟩,fun _ => rfl⟩
      · exact ⟨fun h => (by cases h),fun h => False.elim (h.1 rfl)⟩
    · rw [check,Observed,rejected,forbidden_iff]

end JsProof.Test262.WithStrict
