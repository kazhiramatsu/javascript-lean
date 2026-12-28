import Test262SwitchScopeFrame

/-!
All probes compare through the harness SameValue operation. A positive certificate includes an invocation for every declared destination, an initialized value for every read and successful Script completion with undefined. In the duplicate-var fragment the hoisted binding f remains undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SwitchScope
open Values (Datum)
open GeneratorMeta (unpack repack)

structure Assertion where
  name : Option String
  expected : Datum
  deriving Lean.ToExpr

def actual (s : Store) : Option String → Option Datum
  | none => some s.outer
  | some name => s.call name

def Store.logged (s : Store) (p : Assertion) :=
  {s with reads := (p.name,p.expected)::s.reads}

inductive Action where
  | enter (b : Block)
  | compare (p : Assertion)
  deriving Lean.ToExpr

def Action.step : Action → Store → Option (V × Store)
  | .enter b,s => do
    let (.normal (some x),t) ← b.evaluate s | none
    pure (x,t)
  | .compare p,s => do
    let v ← actual s p.name
    guard (Harness.same v p.expected)
    pure (.undef,s.logged p)

inductive Step : Action → Store → V → Store → Prop where
  | enter : Executed b s (.normal (some x),t) → Step (.enter b) s x t
  | compare : actual s p.name = some p.expected → Step (.compare p) s .undef (s.logged p)

theorem step_iff {a : Action} {s x t} :
    a.step s = some (x,t) ↔ Step a s x t := by
  constructor
  · intro ok
    cases a with
    | enter b =>
      obtain ⟨⟨r,u⟩,ran,eq⟩ := unpack ok
      cases r with
      | normal slot =>
        cases slot <;> cases eq
        exact .enter (evaluate_iff.mp ran)
      | _ => cases eq
    | compare p =>
      obtain ⟨v,hit,ok⟩ := unpack ok
      obtain ⟨_,same,eq⟩ := unpack ok
      have value := (Harness.same_iff _ _).mp (GeneratorMeta.guarded same)
      cases eq
      exact .compare (hit.trans (congrArg some value))
  · intro spec
    cases spec with
    | enter ran => exact repack (evaluate_iff.mpr ran) rfl
    | compare hit =>
      refine repack hit (repack (x := ()) ?_ rfl)
      unfold guard;rw [ite_eq_left ((Harness.same_iff _ _).mpr rfl)];rfl

def run : List Action → V → Store → Option (V × Store)
  | [],v,s => some (v,s)
  | a::rest,_,s => do
    let (v,t) ← a.step s
    run rest v t

inductive Trace : List Action → V → Store → V → Store → Prop where
  | done : Trace [] v s v s
  | step : Step a s v t → Trace rest v t x u → Trace (a::rest) old s x u

theorem run_iff {as v s x t} : run as v s = some (x,t) ↔ Trace as v s x t := by
  constructor
  · induction as generalizing v s with
    | nil => intro ok;cases ok;exact .done
    | cons a rest ih =>
      intro ok
      obtain ⟨⟨w,u⟩,first,hit⟩ := unpack ok
      exact .step (step_iff.mp first) (ih hit)
  · intro spec
    induction spec with
    | done => rfl
    | step act _ ih => exact repack (step_iff.mpr act) ih

theorem Step.valid {a s v t} (hit : Step a s v t) (h : Fresh s) : Fresh t := by
  cases hit with
  | enter ran => exact ran.fresh h
  | compare => exact h

theorem Trace.valid {as v s x t} (hit : Trace as v s x t) (h : Fresh s) : Fresh t := by
  induction hit with
  | done => exact h
  | step act _ ih => exact ih (act.valid h)

inductive Mode where
  | lexical (v : Datum)
  | evaluated
  | bare
  deriving Lean.ToExpr

def Mode.evalEnabled : Mode → Bool
  | .evaluated => true
  | _ => false

def Mode.start : Mode → Store
  | .lexical v => {outer := v}
  | .evaluated => Store.capture {outer := .undef} "probeBefore" .global
  | .bare => {outer := .undef}

theorem Mode.valid (mode : Mode) : Fresh mode.start := by
  intro i _
  cases mode <;> rfl

structure Program where
  mode : Mode
  names : List String
  actions : List Action
  deriving Lean.ToExpr

def checkedProbe (s : Store) (name : String) :=
  (lookup name s.saved).isSome && (lookup (some name) s.reads).isSome

def complete (p : Program) (s : Store) : Bool :=
  match p.mode with
  | .lexical _ => s.evals.isEmpty && p.names.all (checkedProbe s)
  | .evaluated => !s.evals.isEmpty && p.names.all (checkedProbe s)
  | .bare => s.evals.isEmpty && s.saved.isEmpty && s.reads.isEmpty && decide (s.outer = .undef)

def check (p : Program) := match run p.actions .undef p.mode.start with
  | some (.primitive .undef,s) => complete p s
  | _ => false

def Observed (p : Program) := ∃ s, Trace p.actions .undef p.mode.start .undef s ∧
  complete p s = true ∧ Fresh s

theorem check_iff {p} : check p = true ↔ Observed p := by
  constructor
  · intro ok
    unfold check at ok
    cases ran : run p.actions .undef p.mode.start with
    | none => rw [ran] at ok;cases ok
    | some pair =>
      rw [ran] at ok
      obtain ⟨v,s⟩ := pair
      cases v with
      | primitive d =>
        cases d with
        | undef =>
          have trace := run_iff.mp ran
          exact ⟨s,trace,ok,trace.valid p.mode.valid⟩
        | _ => cases ok
      | _ => cases ok
  · rintro ⟨s,trace,result,_⟩
    rw [check,run_iff.mpr trace]
    exact result

end JsProof.Test262.SwitchScope
