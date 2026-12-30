import Test262AwaitReactionQueue
import Test262FunctionNewRealm

/-!
PromiseResolve, Await and deferred thenable calls. The heap covers the reachable then descriptor, receiver and error identity. The deferred call uses one resolving pair, and rejects with the original exception when its body throws.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AwaitReaction
open JsProof.Objects
open JsProof.Values (Datum Number Text)
open GeneratorMeta (V key num)
open FunctionNew (Store deny)
open Async (unitResult)
open AsyncEdge (World bind_some guard_true)
open Deferred (Batch Driver Transition Execution)

def receiver := Async.Value.object 4
def reason := Async.Value.object 7
def numeric (n : Nat) := Async.Value.scalar (.number (.ofNat n))
def abrupt := Async.Outcome.rejected reason

inductive Handler where
  | deliver (n : Nat)
  | raise
  | increment
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Member where
  | inert (n : Nat)
  | callable (body : Handler)
  deriving Repr, DecidableEq, Lean.ToExpr

def Member.entry : Member → V
  | .inert n => num n
  | .callable _ => .object 5

def Member.target (m : Member) : Object :=
  {prototype := some 0, properties := [(key "then",.data m.entry true true true)]}

def Member.store (m : Member) : Store :=
  let first := (FunctionNew.start.allocate m.target).2
  match m with
  | .inert _ => first
  | .callable f =>
    let name := match f with | .increment => "" | _ => "then"
    let second := (first.allocate (FunctionNew.ordinaryFunction name 2 6)).2
    let third := (second.allocate (FunctionNew.ordinaryPrototype 5)).2
    match f with
    | .raise => (third.allocate {prototype := some 0}).2
    | _ => third

theorem fetched (m : Member) :
    Get deny m.store 4 (key "then") (.object 4) 1 (.normal m.entry,m.store) ∧
    m.store.node 4 = some m.target := by
  cases m with
  | inert => exact ⟨get_iff.mpr rfl,rfl⟩
  | callable f => cases f <;> exact ⟨get_iff.mpr rfl,rfl⟩

theorem error_identity :
    (Member.callable .raise).store.node 7 = some {prototype := some 0} ∧ reason ≠ receiver :=
  ⟨rfl,by intro h;cases h⟩

inductive Operand where
  | direct (v : Datum)
  | native (result : Async.Outcome)
  | ordinary (m : Member)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Resolution where
  | now (out : Async.Outcome)
  | later (fn : Handler)
  deriving Repr, DecidableEq, Lean.ToExpr

def resolve : Operand → Resolution
  | .direct x => .now (.fulfilled (.scalar x))
  | .native r => .now r
  | .ordinary (.inert _) => .now (.fulfilled receiver)
  | .ordinary (.callable fn) => .later fn

inductive Resolved : Operand → Resolution → Prop where
  | direct : Resolved (.direct v) (.now (.fulfilled (.scalar v)))
  | native : Resolved (.native out) (.now out)
  | inert (n : Nat) :
      Get deny (Member.inert n).store 4 (key "then") (.object 4) 1 (.normal (num n),(Member.inert n).store) →
      Resolved (.ordinary (.inert n)) (.now (.fulfilled receiver))
  | callable (f : Handler) :
      Get deny (Member.callable f).store 4 (key "then") (.object 4) 1 (.normal (.object 5),(Member.callable f).store) →
      Resolved (.ordinary (.callable f)) (.later f)

theorem resolve_iff : resolve x = r ↔ Resolved x r := by
  constructor
  · intro eq
    subst r
    cases x with
    | direct => exact .direct
    | native => exact .native
    | ordinary m =>
      cases m with
      | inert n => exact .inert n (fetched _).1
      | callable f => exact .callable f (fetched _).1
  · intro h; cases h <;> rfl

inductive Callback where
  | resolve (id : Nat)
  | reject (id : Nat)
  deriving Repr, DecidableEq

def arguments (id : Nat) := [Callback.resolve id,.reject id]

inductive Exit where
  | called (k : Callback) (x : Async.Value)
  | thrown (reason : Async.Value)
  deriving Repr, DecidableEq

def invoke (count : Nat) : Handler → Async.Value → List Callback → Option Exit
  | f,.object 4,[.resolve i,.reject j] => do
    guard (i = j)
    match f with
    | .deliver n => pure (.called (.resolve i) (numeric n))
    | .raise => pure (.thrown reason)
    | .increment => pure (.called (.resolve i) (numeric (count+1)))
  | _,_,_ => none

def apply (id : Nat) : Exit → Option Async.Outcome
  | .called (.resolve i) v => do guard (id = i); pure (.fulfilled v)
  | .called (.reject i) v => do guard (id = i); pure (.rejected v)
  | .thrown e => pure (.rejected e)

def Handler.result (count : Nat) : Handler → Async.Outcome
  | .deliver n => .fulfilled (numeric n)
  | .raise => abrupt
  | .increment => .fulfilled (numeric (count+1))

def dispatch (id count : Nat) (f : Handler) (x : Async.Value) :=
  invoke count f x (arguments id) >>= apply id

theorem dispatch_iff {id : Nat} :
    dispatch id count f x = some r ↔ x = receiver ∧ r = f.result count := by
  have runs : dispatch id count f receiver = some (f.result count) := by
    cases f <;> simp only [dispatch,receiver,invoke,arguments,guard,ite_true,
      Option.pure_def,Option.bind_eq_bind,Option.bind_some,apply] <;> rfl
  constructor
  · intro h
    cases x with
    | object i =>
      match i with
      | 4 => exact ⟨rfl,Option.some.inj (h.symm.trans runs)⟩
      | 0 | 1 | 2 | 3 | _+5 => cases h
    | _ => cases h
  · rintro ⟨rfl,rfl⟩; exact runs

variable {K : Type}

/-- The fresh promise for an explicit Promise.resolve/reject is the very promise subscribed to by Await. -/
def suspend (id : Nat) (enqueue : Nat → Handler → K) (resume : K)
    (x : Operand) : List (Batch K) :=
  match resolve x with
  | .now out => [.sync [.alloc,.settle id out,.on id resume]]
  | .later body => [.sync [.alloc],.enqueue (enqueue id body) receiver,.sync [.on id resume]]

theorem deferred (s : Async.State K) (enqueue : Nat → Handler → K) (resume : K) (f : Handler) :
    Deferred.issue s (suspend s.fresh enqueue resume (.ordinary (.callable f))) =
      some { (s.alloc.put s.fresh (.pending [resume])) with
        queue := s.queue ++ [(enqueue s.fresh f,Async.Outcome.fulfilled receiver)] } := by
  let u := {s.alloc with queue := s.alloc.queue ++ [(enqueue s.fresh f,Async.Outcome.fulfilled receiver)]}
  have pending : u.lookup s.fresh = some (.pending []) := s.allocated
  simp only [Deferred.issue,suspend,resolve,AsyncEdge.issue,AsyncEdge.Op.apply,
    Option.bind_eq_bind,Option.bind_some]
  rw [Async.State.subscribe_pending pending]; rfl

theorem immediate (s : Async.State K) (enqueue : Nat → Handler → K) (resume : K) (x : Operand)
    (h : resolve x = .now r) (ok : r.supported = true) :
    ∃ t, Deferred.issue s (suspend s.fresh enqueue resume x) = some t ∧
      t.fresh = s.fresh+1 ∧ t.lookup s.fresh = some (.settled r) ∧
      t.queue = s.queue ++ [(resume,r)] := by
  let u := s.alloc.notify s.fresh [] r
  have settled : u.lookup s.fresh = some (.settled r) := s.alloc.put_here _ _
  refine ⟨{u with queue := u.queue ++ [(resume,r)], unhandled := u.unhandled.erase s.fresh},
    ?_,rfl,settled,?_⟩
  · rw [suspend,h]
    simp only [Deferred.issue,AsyncEdge.issue,AsyncEdge.Op.apply,Option.bind_eq_bind,
    Option.bind_some,Async.State.settle_pending s.allocated r ok]
    rw [Async.State.subscribe_settled settled]
    rfl
  change (s.queue ++ []) ++ [(resume,r)] = _
  rw [List.append_nil]

end JsProof.Test262.AwaitReaction
