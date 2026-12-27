import Test262ForOfScopeLoops

/-!
Source programs specify exact comparisons or the post-state after
an empty noStrict loop. No eval is admitted in either non-eval profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Lexical
inductive Mode where
  | both | sloppy | eval
  deriving Lean.ToExpr, DecidableEq

inductive Action where
  | tdz (immutable : Bool) (outer : Atom)
  | counter (immutable : Bool) (a b c : Nat)
  | boundary (outer a b : Atom)
  | pattern (x : Atom)
  | varWrites (xs : List Atom)
  deriving Lean.ToExpr

def Action.observe : Action → Option (List Answer)
  | .tdz _ old => do
    let h : Memory := { outside := .initialized old }
    let got ← load h (temporary globals true)
    pure [got]
  | .counter imm a b c => sumCalls imm a b c
  | .boundary out a b => select out a b
  | .pattern x => destructured x
  | .varWrites xs => readVar xs

theorem shadow_before_iteration (immutable x) :
    Action.observe (.tdz immutable x) = some [.referenceError] := rfl

/-- On an empty iteration, the bare identifier statement is never
evaluated. After ASI, the following block is empty or a separate
assignment to the hoisted var. -/
structure EmptyResult where
  visits : Nat
  value : Answer
  completion : Atom
  deriving Lean.ToExpr, DecidableEq

def emptyLoop (trailing : Option Atom) : Option EmptyResult := do
  let start : Memory := {outside := .initialized .undef}
  let (h,completion) := match trailing with
    | none => (start,Objects.Value.undef)
    | some v => (start.outerWrite v,v)
  let x ← load h globals
  pure ⟨0,x,completion⟩

theorem empty_no_read :
    emptyLoop none = some ⟨0,.normal .undef,.undef⟩ := rfl

theorem separate_write (v) :
    emptyLoop (some v) = some ⟨0,.normal v,v⟩ := rfl

inductive Program where
  | compare (action : Action) (expected : List Answer)
  | scope (experiment : Experiment)
  | asi (trailing : Option Atom)
  deriving Lean.ToExpr

def check : Program → Bool
  | .compare a wants => decide (a.observe = some wants)
  | .scope p => p.check
  | .asi after => decide (emptyLoop after = some
      ⟨0,.normal (after.getD .undef),after.getD .undef⟩)

inductive Observed : Program → Prop
  | compare {a : Action} : a.observe = some wants → Observed (.compare a wants)
  | scope {p : Experiment} :
      (∀ q ∈ p.checks, (perform p).call q.site = some q.expected) → Observed (.scope p)
  | empty {after : Option Atom} : emptyLoop after = some ⟨0,.normal (after.getD .undef),after.getD .undef⟩ →
      Observed (.asi after)

theorem check_iff {p} : check p = true ↔ Observed p := by
  constructor
  · intro ok
    cases p with
    | compare => exact .compare (of_decide_eq_true ok)
    | scope => exact .scope (experiment_iff.mp ok)
    | asi => exact .empty (of_decide_eq_true ok)
  · intro h
    cases h with
    | compare run => exact decide_eq_true run
    | scope ok => exact experiment_iff.mpr ok
    | empty run => exact decide_eq_true run

end JsProof.Test262.ForOf.Lexical
