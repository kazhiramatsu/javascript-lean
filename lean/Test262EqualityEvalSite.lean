import Test262EvalPreflightState
import Test262BinaryEval
import Test262EqualityIdentityRead

/-!
ECMA-262 16th edition §§13.5.2 and 19.2.1. The exact dynamic text is parsed by EvalPreflight. Its empty completion becomes undefined. There is one transition from a clean environment to the mode-specific post-eval environment. The two-state evaluator has no second dynamic edge.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EqualityEval
open Values (Text)
open GeneratorMeta (V key ascii num str flag unpack repack)
open EvalPreflight (State Body engine Destination)
open EqualityIdentity (Operator)
open AnnexProperty (allowed permit)

def source := ascii "var x"
def declaration : Body := ⟨false,[⟨.binding,"x"⟩]⟩
def initial : State := {
  globalObj := LexicalDynamic.freshRealm.put (key "undefined") (.data .undef false false false)
  outer := [] }

def finalState (mode : Bool) : State :=
  let whereTo := if mode then Destination.privateEval else .global
  let globalObj := if mode then initial.globalObj
    else initial.globalObj.put (key "x") (.data .undef true true true)
  {initial with globalObj,creation := some (whereTo,"x",.undef)}

def state (mode seen : Bool) := if seen then finalState mode else initial

theorem pristine (mode seen : Bool) :
    (state mode seen).globalObj.own (key "undefined") = some (.data .undef false false false) ∧
    (state mode seen).globalObj.own (key "eval") =
      some (.data LexicalDynamic.intrinsic true false true) ∧
    (state mode seen).outer = [] := by
  cases mode <;> cases seen <;> exact ⟨rfl,rfl,rfl⟩

theorem parsed : EvalPreflight.Recovered source declaration :=
  EvalPreflight.recovered (text:=source) (b:=declaration) rfl

def Performed (mode : Bool) (before after : State) :=
  before.globalObj.own (key "eval") = some (.data LexicalDynamic.intrinsic true false true) ∧
  EvalResult.Performs (engine {}) true ⟨mode,true⟩ (.primitive (.text source)) before
    (.normal .undef) after

theorem eval_call (mode : Bool) : Performed mode initial (finalState mode) := by
  refine ⟨rfl,EvalResult.perform_iff.mp ?_⟩
  apply EvalResult.completed (p:=declaration) (directive:=false) (c:=.empty) rfl
  cases mode <;> rfl

theorem no_permission (mode : Bool) (s : State) :
    EvalResult.perform (engine {}) false ⟨mode,true⟩ (.primitive (.text source)) s = none := rfl

theorem strict_effect (ok : Performed true initial t) :
    t.globalObj = initial.globalObj ∧ t.globalObj.own (key "x") = none ∧
    t.creation = some (.privateEval,"x",.undef) := by
  have eq := (EvalResult.deterministic ok.2 (eval_call true).2).2
  rw [eq]; exact ⟨rfl,rfl,rfl⟩

theorem sloppy_effect (ok : Performed false initial t) :
    t.globalObj.own (key "x") = some (.data .undef true true true) ∧
    t.creation = some (.global,"x",.undef) ∧
    ∀ k, k ≠ key "x" → t.globalObj.own k = initial.globalObj.own k := by
  have eq := (EvalResult.deterministic ok.2 (eval_call false).2).2
  rw [eq]
  exact ⟨rfl,rfl,fun _ ne => Objects.Object.own_put_other initial.globalObj ne _⟩

inductive Term where
  | undef
  | discard
  | null
  | direct
  deriving Lean.ToExpr

def eval (seen : Bool) : Term → Option (V × Bool)
  | .undef | .discard => some (.undef,seen)
  | .null => some (.primitive .null,seen)
  | .direct => if seen then none else some (.undef,true)

inductive Evaluated (mode seen : Bool) : Term → V × Bool → Prop where
  | undef : (state mode seen).globalObj.own (key "undefined") =
      some (.data .undef false false false) → Evaluated mode seen .undef (.undef,seen)
  | discard : (∀ h, BinaryScript.evaluate mode (.unary .discard (.literal (num 0))) h =
      some (.ok .undef,h)) → Evaluated mode seen .discard (.undef,seen)
  | null : Evaluated mode seen .null (.primitive .null,seen)
  | direct : seen = false → EvalPreflight.Recovered source declaration →
      Performed mode (state mode seen) (state mode true) →
      Evaluated mode seen .direct (.undef,true)

theorem eval_iff : eval seen term = some out ↔ Evaluated mode seen term out := by
  constructor
  · intro ok
    cases term with
    | undef => cases ok; exact .undef (pristine mode seen).1
    | discard => cases ok; exact .discard (fun _ => rfl)
    | null => cases ok; exact .null
    | direct =>
      cases seen with
      | true => cases ok
      | false => cases ok; exact .direct rfl parsed (eval_call mode)
  · intro steps
    cases steps with
    | undef | discard | null => rfl
    | direct no _ _ => rw [no];rfl

end JsProof.Test262.EqualityEval
