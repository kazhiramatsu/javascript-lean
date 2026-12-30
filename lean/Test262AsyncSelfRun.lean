import Test262AsyncSelfInput

/-!
When the argument is not callable the call is rejected at entry. A returned bad then value instead triggers the catch. A successful batch has a nonempty trace and checked array contents.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncSelf
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (equal same_iff returns exact_test)
open ResourceStack (gate)

structure Batch where
  kind : String
  callback : Bool
  args : List Value
  expected : List Bool
  deriving Lean.ToExpr

inductive Program where
  | missing (msg : Text)
  | immediate (msg : Text)
  | many (p : Batch)
  deriving Lean.ToExpr

def reject (strict : Bool) (v : V) (body : Action) : Action := fun h => do
  guard (HarnessSelf.callable v = false)
  let (e,t) ← failure strict wrongInput h
  deliver strict body e t

def trial (strict : Bool) (p : Batch) (x : Value) (h : World) : Option World := do
  let handler := report strict p.kind
  if p.callback then
    let t := (h.allocate HarnessSelf.functionObject).2
    finish (enabled strict (guarded strict (badThen strict x) handler) t)
  else
    let (v,t) ← value strict h x
    finish (enabled strict (reject strict v handler) t)

inductive Trial (strict : Bool) (p : Batch) (x : Value) (h u : World) : Prop where
  | rejected : p.callback = false → value strict h x = some (v,t) →
      HarnessSelf.callable v = false → failure strict wrongInput t = some (e,a) →
      deliver strict (report strict p.kind) e a = some (.normal (some .undef),u) →
      Trial strict p x h u
  | callback : p.callback = true → h.allocate HarnessSelf.functionObject = (i,t) →
      fetch strict "$DONE" t = some (.object 37) →
      TryFlow.Execution .undef (badThen strict x)
        (some (TryCatch.catchAs "syncError" (forward strict (report strict p.kind)))) none t
        (.normal (some .undef),u) → Trial strict p x h u

theorem tried {strict p x h u} (ok : trial strict p x h = some u) :
    Trial strict p x h u := by
  rw [trial] at ok
  cases callback : p.callback with
  | true =>
    rw [callback] at ok
    have hit := admitted (finished ok)
    exact .callback callback rfl hit.1 (caught hit.2)
  | false =>
    rw [callback] at ok
    obtain ⟨⟨v,t⟩,read,rest⟩ := (Assign.bind_some_iff (x := value strict h x)).mp ok
    have allowed := (admitted (finished rest)).2
    obtain ⟨_,noncallable,rest⟩ := Assign.bind_some_iff.mp allowed
    obtain ⟨⟨e,a⟩,error,last⟩ := Assign.bind_some_iff.mp rest
    exact .rejected callback read (gate.mp noncallable) error last

def runAll (strict : Bool) (p : Batch) : List Value → World → Option World
  | [],h => some h
  | x::xs,h => do runAll strict p xs (← trial strict p x h)

inductive Trace (strict : Bool) (p : Batch) : List Value → World → World → Prop where
  | done : Trace strict p [] h h
  | step : Trial strict p x h t → Trace strict p xs t u → Trace strict p (x::xs) h u

theorem traced {strict p xs h t} (ok : runAll strict p xs h = some t) : Trace strict p xs h t := by
  induction xs generalizing h with
  | nil => cases ok; exact .done
  | cons x xs ih =>
    obtain ⟨u,first,last⟩ := Assign.bind_some_iff.mp ok
    exact .step (tried first) (ih last)

def batch (strict : Bool) (p : Batch) : Option World := do
  guard (p.args.isEmpty = false)
  let h ← withDone strict 37
  let t ← prepareLog "doneValues" h
  let u ← runAll strict p p.args t
  compare strict "doneValues" (p.expected.map flag) u

def Batch.Passed (strict : Bool) (p : Batch) (z : World) : Prop :=
  p.args.isEmpty = false ∧
    ∃ h t u, withDone strict 37 = some h ∧ prepareLog "doneValues" h = some t ∧
      Trace strict p p.args t u ∧ Compared strict "doneValues" (p.expected.map flag) u z

theorem passed {strict p z} (ok : batch strict p = some z) : Batch.Passed strict p z := by
  obtain ⟨_,nonempty,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨h,done,rest⟩ := (Assign.bind_some_iff (x := withDone strict 37)).mp rest
  obtain ⟨t,log,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,all,last⟩ := Assign.bind_some_iff.mp rest
  exact ⟨gate.mp nonempty,h,t,u,done,log,traced all,compared last⟩

def run (strict : Bool) : Program → Option World
  | .missing msg => without strict msg
  | .immediate msg => called strict msg
  | .many b => batch strict b

def Execution (strict : Bool) (t : World) : Program → Prop
  | .missing msg => Without strict msg t
  | .immediate msg => Called strict msg t
  | .many p => Batch.Passed strict p t

theorem executed {strict p t} (ok : run strict p = some t) : Execution strict t p := by
  cases p with
  | missing => exact disabled ok
  | immediate => exact observed ok
  | many => exact passed ok

def Runs (p : Program) := ∀ strict, ∃ t, run strict p = some t ∧ Execution strict t p
def approved (p : Program) := (run false p).isSome && (run true p).isSome

theorem complete {p strict} : (run strict p).isSome = true ↔
    ∃ t, run strict p = some t ∧ Execution strict t p := by
  constructor
  · intro ok
    cases eq : run strict p with
    | none => rw [eq] at ok;cases ok
    | some t => exact ⟨t,rfl,executed eq⟩
  · rintro ⟨t,eq,_⟩;rw [eq];rfl

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true]
  exact ⟨fun ⟨f,t⟩ s => by cases s;exact complete.mp f;exact complete.mp t,
    fun ok => ⟨complete.mpr (ok false),complete.mpr (ok true)⟩⟩

end JsProof.Test262.AsyncSelf
