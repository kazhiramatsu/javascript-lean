import Test262DescriptorFlow
import Test262DescriptorHelperRules

/-! Captured arguments with no remaining writes to mapped formals.
Named calls require the actual closure to return its arguments object.
The projection preserves visible entries and does not expose callee. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorCapture
open Objects
open DescriptorScripts (Store Statement V Scalar localFunction runBodyAt eval actuals)
open Objects.Assign (bind_some_iff)

inductive Source where
  | base
  | fresh
  | named (x : String)
  deriving Repr, Lean.ToExpr

structure Command where
  origin : Source
  stmt : Statement
  deriving Repr, Lean.ToExpr

abbrev Program := List Command

def checkOrigin (h : Store) : Source → Bool
  | .base | .fresh => true
  | .named x => match localFunction h x with
    | some (_,.returnsArguments) => true
    | _ => false

def Called (h : Store) : Source → Prop
  | .base | .fresh => True
  | .named x => ∃ f, localFunction h x = some (f,.returnsArguments)

theorem called_iff {h origin} : checkOrigin h origin = true ↔ Called h origin := by
  cases origin with
  | base | fresh => exact iff_of_true rfl trivial
  | named x =>
    rw [checkOrigin,Called]
    constructor
    · intro known
      cases lookup : localFunction h x with
      | none => rw [lookup] at known;cases known
      | some pair =>
        obtain ⟨i,b⟩ := pair
        rw [lookup] at known
        cases b <;> try cases known
        exact ⟨i,rfl⟩
    · rintro ⟨i,found⟩
      rw [found]

theorem captured {h : Store} {args : List Scalar} {v : V} {t : Store}
    (ok : eval h (.actuals args) = some (.normal v,t)) (receiver : V) :
    ∃ vs i, args.mapM DescriptorScripts.scalarValue = some vs ∧
      runBodyAt h receiver vs .returnsArguments = some (v,t) ∧
      v = .object i ∧ h.node i = none ∧
      t.node i = some (Arguments.visible DescriptorScripts.root vs) ∧
      ∀ j o, h.node j = some o → t.node j = some o := by
  rw [eval] at ok
  obtain ⟨vs,values,created⟩ := bind_some_iff.mp ok
  have run : runBodyAt h receiver vs .returnsArguments = some (v,t) := by
    rw [runBodyAt,created]
    rfl
  have isObject : ∃ i, v = .object i := by
    unfold actuals at created
    obtain ⟨_,_,eq⟩ := bind_some_iff.mp created
    cases eq
    exact ⟨_,rfl⟩
  obtain ⟨i,rfl⟩ := isObject
  obtain ⟨_,fresh,node,frame⟩ := DescriptorScripts.fresh_arguments h vs created
  exact ⟨vs,i,values,run,rfl,fresh,node,frame⟩

def step (strict helper : Bool) (h : Store) (q : Command) : Option Store := do
  guard (checkOrigin h q.origin)
  DescriptorScripts.step strict helper h q.stmt

def Step (strict helper : Bool) (h : Store) (q : Command) (t : Store) :=
  Called h q.origin ∧ DescriptorScripts.Acts strict helper h q.stmt t

theorem step_iff {strict helper h q t} :
    step strict helper h q = some t ↔ Step strict helper h q t := by
  rw [step,Step,DescriptorScripts.guard_then,called_iff,DescriptorScripts.step_iff]

def run (strict helper : Bool) : Store → Program → Option Store
  | h,[] => some h
  | h,q::qs => do run strict helper (← step strict helper h q) qs

inductive Executes (strict helper : Bool) : Store → Program → Store → Prop where
  | nil : Executes strict helper h [] h
  | cons : Step strict helper h q t → Executes strict helper t qs u →
      Executes strict helper h (q::qs) u

theorem run_iff {strict helper h p u} :
    run strict helper h p = some u ↔ Executes strict helper h p u := by
  induction p generalizing h with
  | nil =>
    constructor
    · intro ok;cases ok;exact .nil
    · intro ok;cases ok;rfl
  | cons q qs ih =>
    rw [run]
    constructor
    · intro ok
      obtain ⟨t,first,rest⟩ := bind_some_iff.mp ok
      exact .cons (step_iff.mp first) (ih.mp rest)
    · intro ok
      cases ok with
      | cons done more => exact bind_some_iff.mpr ⟨_,step_iff.mpr done,ih.mpr more⟩

def start (p : Program) := DescriptorScripts.initial (p.map Command.stmt)

def check (helper : Bool) (p : Program) :=
  (run false helper (start p) p).isSome && (run true helper (start p) p).isSome

def Verified (helper : Bool) (p : Program) := ∀ strict, ∃ t, Executes strict helper (start p) p t

theorem verified {helper p} (ok : check helper p = true) : Verified helper p := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  intro strict
  have valid : (run strict helper (start p) p).isSome = true := by
    cases strict
    · exact a
    · exact b
  cases done : run strict helper (start p) p with
  | some t => exact ⟨t,run_iff.mp done⟩
  | none => rw [done] at valid;cases valid

end JsProof.Test262.DescriptorCapture
