import Test262ReferenceVoidCall

/-!
The one sloppy-only case assigns to the nonwritable undefined binding. The strict counterfactual produces a TypeError. Declarations preserve the strict directive's statement value, while calls and conditional statements explicitly yield undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceVoid
open Values (Text)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor)
open Objects.Compound
open WithEval (globalScope)
open ReferenceDelete (context global start put read cell own state ordinary constant)
open FunctionReturn (enter)
open StaticArrow (directive appendValue finishScript)

inductive Program where
  | bindNull | bindUndef | voids | tests | shadow | locked | absent | checked
  deriving Lean.ToExpr, DecidableEq

def Program.sloppy : Program → Bool
  | .locked => true
  | _ => false

def Program.declaration : Program → Bool
  | .bindNull | .bindUndef | .shadow | .locked => true
  | _ => false

def execute (fail : Branch) (strict : Bool) : Program → Option (Option V × World)
  | .bindNull => do
    pure (none,← put "x" (constant (.primitive .null)) (start ["x"]) strict)
  | .bindUndef => do
    pure (none,← put "x" (ReferenceDelete.fetch strict "undefined") (start ["x"]) strict)
  | .voids => do pure (some .undef,← voidChecks fail strict)
  | .tests => do pure (some .undef,← returns fail strict)
  | .shadow => some (none,start ["undefined"])
  | .locked => do
    pure (none,← put "undefined" (constant (num 1)) (start ["undefined"]) strict)
  | .absent => do pure (some .undef,← missing fail strict)
  | .checked => do
    let (v,h) ← call fail strict .checked single
    pure (some v,h)

def run (fail : Branch) (strict : Bool) (p : Program) :
    Option (Objects.Outcome Unit V) := do
  let (slot,h) ← execute fail strict p
  pure (finishScript (appendValue (directive strict) (.normal slot)),h)

def final : Program → World
  | .bindNull => state (global.put (key "x") (cell (.primitive .null)))
  | .bindUndef => start ["x"]
  | .absent => ((start []).allocate ordinary).2
  | .tests => pair
  | .checked => single
  | _ => start []

def completion (strict : Bool) (p : Program) : V :=
  if strict && p.declaration then str "use strict" else .undef

theorem retained :
    start ["undefined"] = start [] ∧
    own (start ["undefined"]) "undefined" = some (.data .undef false false false) :=
  ⟨rfl,rfl⟩

theorem read_only (v : V) :
    Objects.Assignment.Executes
      (ReferenceDelete.actions false "undefined" (constant v)) (start ["undefined"])
      (.normal v,start []) ∧
    Objects.Assignment.Executes
      (ReferenceDelete.actions true "undefined" (constant v)) (start ["undefined"])
      (.typeError,start []) :=
  ⟨Objects.Assignment.run_iff.mp rfl,Objects.Assignment.run_iff.mp rfl⟩

theorem projected (fail : Branch) (strict : Bool) (p : Program)
    (mode : p.sloppy = false ∨ strict = false) :
    execute fail strict p =
      some ((if p.declaration then none else some .undef),final p) := by
  cases strict <;> cases p <;> first | rfl | rcases mode with m|m <;> cases m

theorem completed (fail : Branch) (strict : Bool) (p : Program)
    (mode : p.sloppy = false ∨ strict = false) :
    run fail strict p = some (.normal (completion strict p),final p) := by
  unfold run
  rw [projected fail strict p mode]
  cases strict <;> cases p <;> rfl

theorem checked_iff {strict p} :
    (p.sloppy = false ∨ strict = false) ↔
      ∀ fail, run fail strict p = some (.normal (completion strict p),final p) := by
  constructor
  · intro mode fail
    exact completed _ _ _ mode
  · intro ran
    cases strict with
    | false => exact .inr rfl
    | true =>
      cases p <;> first | exact .inl rfl | cases ran (fun _ => none)

end JsProof.Test262.ReferenceVoid
