import Test262ErmAdoptReject

/-!
Six operations share one realm. The first source function exists but the source calls a different name. The last operations invoke registered callbacks only upon closing the stack.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmAdopt
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family load gate Reads load_iff)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame Env resolve hooks)
open ErmOrder (Method)
open ErmLocal (runLocal local_trace stack useName)

open ErmSync (log compare)

structure Batch where
  first : Nat
  resource : Method
  last : Nat
  expected : List Nat
  deriving Lean.ToExpr, Repr

structure Program where
  defined : String
  called : String
  adoptCheck : String
  deferClosed : String
  deferCheck : String
  inert : Nat
  adoption : Nat
  badOnDispose : Nat
  adopt : Batch
  consoleArg : Nat
  badDefer : Nat
  defer : Batch
  deriving Lean.ToExpr, Repr

def Program.names (p : Program) :=
  [p.defined,p.adoptCheck,p.deferClosed,p.deferCheck,"valuesNormal","deferValuesNormal"]

def unique : List String → Bool
  | [] => true
  | x::xs => !xs.contains x && unique xs

/-- Expression-bodied defer returns the array length. A successful
    callback's return value cannot change the pending completion. -/
theorem drop_length (prior : Resources.Pending V) (length : V) (h : World) :
    Resources.combine 39 prior (.ok length,h) =
      Resources.combine 39 prior (.ok .undef,h) := rfl

def Batch.ops (p : Batch) (deferred : Bool) :=
  [log,stack .sync,ErmOrder.add deferred p.first,ErmSync.item true "disposable" p.resource,
    useName "disposable",ErmOrder.add deferred p.last,.close "stack" false]

def scope (deferred : Bool) (p : Batch) (h : World) : Option World := do
  let f ← runLocal .sync ["stack","disposable","disposed"] (p.ops deferred) h
  compare f.env f.heap p.expected

def Scoped (deferred : Bool) (p : Batch) (h u : World) : Prop :=
  ∃ f t, ErmLocal.frame .sync ["stack","disposable","disposed"] h = some f ∧
    ResourceEffect.Trace (p.ops deferred) f t ∧ compare t.env t.heap p.expected = some u

theorem scoped_call {deferred p h u} (ok : scope deferred p h = some u) :
    Scoped deferred p h u := by
  obtain ⟨t,run,last⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨f,init,trace⟩ := local_trace run
  exact ⟨f,t,init,trace,last⟩

def run (p : Program) : Option World := do
  guard (unique p.names)
  let h ← unresolved p.called [] p.names ErmSync.realm
  let t ← reject (invalid "adopt" [p.adoption,p.badOnDispose]) h
  let u ← scope false p.adopt t
  let v ← reject (late p.consoleArg) u
  let w ← reject (invalid "defer" [p.badDefer]) v
  scope true p.defer w

structure Execution (p : Program) (z : World) : Prop where
  bindings : unique p.names = true
  phases : ∃ h t u v w, Unresolved p.called [] p.names ErmSync.realm h ∧
    Denied (invalid "adopt" [p.adoption,p.badOnDispose]) h t ∧
    Scoped false p.adopt t u ∧ Denied (late p.consoleArg) u v ∧
    Denied (invalid "defer" [p.badDefer]) v w ∧ Scoped true p.defer w z

theorem executed {p z} (ok : run p = some z) : Execution p z := by
  obtain ⟨_,uniqueNames,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨h,absent,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨t,adopt,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,first,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨v,closed,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨w,deferred,last⟩ := Assign.bind_some_iff.mp rest
  exact ⟨gate.mp uniqueNames,h,t,u,v,w,early absent,denied adopt,scoped_call first,denied closed,
    denied deferred,scoped_call last⟩

theorem inert_argument (p : Program) (n : Nat) :
    run {p with inert := n} = run p := rfl

def Runs (p : Program) := ∃ h, run p = some h ∧ Execution p h
def approved (p : Program) := (run p).isSome

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · intro ok
    cases answer : run p with
    | none => rw [approved,answer] at ok; cases ok
    | some s => exact ⟨s,answer,executed answer⟩
  · rintro ⟨s,h,_⟩; rw [approved,h]; rfl

end JsProof.Test262.ErmAdopt
