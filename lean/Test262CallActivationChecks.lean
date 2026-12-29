import Test262CallActivationBody

/-!
Every check evaluates its own function body, the optional inherited projection and its expected operand. Earlier successful checks permit evaluation of the following checks, including a parsed else-if branch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallActivation
open GeneratorMeta (V key ascii num str flag unpack repack)
open FunctionReturn (Frame Env fetch)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open ThisForward (Reader)

inductive Expected where
  | number (n : Nat) | string (s : Text) | missing | boolean (b : Bool) | prototype
  deriving Lean.ToExpr

def evaluate (a : Activation) : Expected → Option V
  | .number n => some (num n)
  | .string s => some (.primitive (.text s))
  | .missing => some .undef
  | .boolean b => some (flag b)
  | .prototype => get a.heap 3 "prototype"

structure Check where
  code : Code
  args : List Nat
  projection : Bool
  harness : Bool
  expected : Expected
  deriving Lean.ToExpr

def Check.frame (strict : Bool) (q : Check) := activate strict q.code (q.args.map num)

def Check.observe (a : Activation) (x : V) (q : Check) :=
  if q.projection then inspect a x else some x

def compare (harness : Bool) (x y : V) :=
  if harness then Properties.same x y else GeneratorMeta.strict x y

structure Event where
  entry : Activation
  raw : V
  observed : V
  expected : V

def invoke (strict : Bool) (q : Check) : Option Event := do
  let .true := q.code.permitted strict | none
  let a := q.frame strict
  let x ← arithmetic a q.code.returns
  let v ← q.observe a x
  let w ← evaluate a q.expected
  if compare q.harness v w then some ⟨a,x,v,w⟩ else none

structure Observed (strict : Bool) (q : Check) (ev : Event) : Prop where
  valid : q.code.permitted strict = true
  frame : q.frame strict = ev.entry
  returned : arithmetic ev.entry q.code.returns = some ev.raw
  inspected : q.observe ev.entry ev.raw = some ev.observed
  expected : evaluate ev.entry q.expected = some ev.expected
  agrees : compare q.harness ev.observed ev.expected = true

theorem invoke_iff : invoke strict q = some ev ↔ Observed strict q ev := by
  constructor
  · intro ok
    rw [invoke] at ok
    split at ok
    next allowed =>
      obtain ⟨_,returned,ok⟩ := unpack ok
      obtain ⟨_,inspected,ok⟩ := unpack ok
      obtain ⟨_,expected,ok⟩ := unpack ok
      split at ok
      next cmp => cases ok; exact ⟨allowed,rfl,returned,inspected,expected,cmp⟩
      next => cases ok
    next => cases ok
  · intro ok
    obtain ⟨entry,x,v,w⟩ := ev
    obtain ⟨valid,frame,returned,inspected,expected,cmp⟩ := ok
    dsimp only at frame returned inspected expected cmp
    rw [invoke,valid,frame]
    exact repack returned (repack inspected (repack expected (ite_eq_left cmp)))

def calls (strict : Bool) : List Check → Option (List Event)
  | [] => some []
  | q::qs => do
    let e ← invoke strict q
    pure (e :: (← calls strict qs))

inductive Called (strict : Bool) : List Check → List Event → Prop
  | nil : Called strict [] []
  | next : Observed strict q e → Called strict qs es → Called strict (q::qs) (e::es)

theorem calls_iff : calls strict qs = some out ↔ Called strict qs out := by
  induction qs generalizing out with
  | nil =>
    constructor
    · intro ok; cases ok; exact .nil
    · intro ok; cases ok; rfl
  | cons q qs ih =>
    constructor
    · intro ok
      rw [calls] at ok
      obtain ⟨_,step,ok⟩ := unpack ok
      obtain ⟨_,more,finish⟩ := unpack ok
      cases finish
      exact .next (invoke_iff.mp step) (ih.mp more)
    · intro ok
      cases ok with
      | next step more => exact repack (invoke_iff.mpr step) (repack (ih.mpr more) rfl)

theorem Called.at_index (ran : Called strict qs es) (q : Check)
    (atQ : FunctionReturn.slot i qs = some q) :
    ∃ e, FunctionReturn.slot i es = some e ∧ Observed strict q e := by
  induction ran generalizing i with
  | nil => cases i <;> cases atQ
  | next step _ ih =>
    cases i with
    | zero => cases atQ; exact ⟨_,rfl,step⟩
    | succ n => exact ih atQ

end JsProof.Test262.CallActivation
