import ObjectArrayFromWrites

/-!
ECMA-262 (2025) §23.1.2.3. The evaluated argument list is not an
iterator. Its length is the sole argument to Construct. Otherwise
ArrayCreate receives the length. Every successful index uses
CreateDataPropertyOrThrow, followed by one distinct throwing Set.
The state and physical failure site of each abrupt completion survive.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration.ArrayOf
open Values

structure Ops (S : Type) where
  isConstructor : Heap S → Value → Bool
  construct : Heap S → Value → List Value → Option (Outcome S ObjectId)
  create : Heap S → Nat → Option (Outcome S ObjectId)
  define : Heap S → ObjectId → Nat → Value → Option (Outcome S Unit)
  finish : Heap S → ObjectId → Nat → Option (Outcome S Unit)

inductive Site where
  | construct | create | index (k : Nat) | length | complete
  deriving Repr, DecidableEq, Lean.ToExpr

structure End (S : Type) where
  site : Site
  status : Completion Value
  heap : Heap S

variable {S : Type}

def route (ops : Ops S) (h : Heap S) (c : Value) (n : Nat) :
    Site × Option (Outcome S ObjectId) :=
  if ops.isConstructor h c then
    (.construct,ops.construct h c [ArrayFrom.index n])
  else (.create,ops.create h n)

def close (i : ObjectId) (t : Heap S) : Completion Unit → End S
  | .normal () => ⟨.complete,.normal (.object i),t⟩
  | .typeError => ⟨.length,.typeError,t⟩
  | .throwValue e => ⟨.length,.throwValue e,t⟩

def write (ops : Ops S) (i : ObjectId) : Heap S → Nat → List Value → Option (End S)
  | h,k,[] => do
    let (status,t) ← ops.finish h i k
    return close i t status
  | h,k,x::xs => do
    let (status,t) ← ops.define h i k x
    match status with
    | .normal () => write ops i t (k+1) xs
    | .typeError => return ⟨.index k,.typeError,t⟩
    | .throwValue e => return ⟨.index k,.throwValue e,t⟩

def run (ops : Ops S) (h : Heap S) (c : Value) (xs : List Value) : Option (End S) := do
  let (site,result) := route ops h c xs.length
  let (status,t) ← result
  match status with
  | .normal i => write ops i t 0 xs
  | .typeError => return ⟨site,.typeError,t⟩
  | .throwValue e => return ⟨site,.throwValue e,t⟩

inductive Started (ops : Ops S) (h : Heap S) (c : Value) (n : Nat) :
    Site → Outcome S ObjectId → Prop where
  | construct : ops.isConstructor h c = true →
      ops.construct h c [ArrayFrom.index n] = some out → Started ops h c n .construct out
  | create : ops.isConstructor h c = false →
      ops.create h n = some out → Started ops h c n .create out

inductive Writes (ops : Ops S) (i : ObjectId) : Heap S → Nat → List Value → End S → Prop where
  | finish : ops.finish h i k = some (status,t) →
      Writes ops i h k [] (close i t status)
  | step : ops.define h i k x = some (.normal (),t) → Writes ops i t (k+1) xs out →
      Writes ops i h k (x::xs) out
  | rejected : ops.define h i k x = some (.typeError,t) →
      Writes ops i h k (x::xs) ⟨.index k,.typeError,t⟩
  | thrown : ops.define h i k x = some (.throwValue e,t) →
      Writes ops i h k (x::xs) ⟨.index k,.throwValue e,t⟩

inductive Executes (ops : Ops S) (h : Heap S) (c : Value) (xs : List Value) : End S → Prop where
  | result : Started ops h c xs.length site (.normal i,t) →
      Writes ops i t 0 xs out → Executes ops h c xs out
  | rejected : Started ops h c xs.length site (.typeError,t) →
      Executes ops h c xs ⟨site,.typeError,t⟩
  | thrown : Started ops h c xs.length site (.throwValue e,t) →
      Executes ops h c xs ⟨site,.throwValue e,t⟩

variable {ops : Ops S} {h t : Heap S} {i k : Nat} {c : Value} {xs : List Value}
  {out : End S} {site : Site}

theorem route_iff {status : Completion ObjectId} :
    route ops h c k = (site,some (status,t)) ↔ Started ops h c k site (status,t) := by
  constructor
  · intro ok
    unfold route at ok
    split at ok
    · next yes =>
      cases Prod.mk.inj ok |>.1
      exact .construct yes (Prod.mk.inj ok).2
    · next no =>
      cases Prod.mk.inj ok |>.1
      exact .create (Bool.eq_false_iff.mpr no) (Prod.mk.inj ok).2
  · intro proof
    cases proof with
    | construct yes built => rw [route,yes,ite_eq_left rfl,built]
    | create no built => rw [route,no,ite_eq_right (by decide),built]

theorem write_iff : write ops i h k xs = some out ↔ Writes ops i h k xs out := by
  constructor
  · intro ok
    induction xs generalizing k h with
    | nil =>
      rw [write] at ok
      obtain ⟨⟨a,t⟩,last,done⟩ := Assign.bind_some_iff.mp ok
      cases done
      exact .finish last
    | cons x xs ih =>
      rw [write] at ok
      obtain ⟨⟨a,t⟩,first,next⟩ := Assign.bind_some_iff.mp ok
      cases a with
      | normal y => cases y;exact .step first (ih next)
      | typeError => cases next;exact .rejected first
      | throwValue => cases next;exact .thrown first
  · intro proof
    induction proof with
    | finish last => rw [write,last];rfl
    | step first _ ih => rw [write,first];exact ih
    | rejected first | thrown first => rw [write,first];rfl

theorem run_iff : run ops h c xs = some out ↔ Executes ops h c xs out := by
  constructor
  · intro ok
    unfold run at ok
    cases path : route ops h c xs.length with
    | mk site result =>
      rw [path] at ok
      obtain ⟨⟨status,t⟩,eq,next⟩ := Assign.bind_some_iff.mp ok
      subst result
      cases status with
      | normal => exact .result (route_iff.mp path) (write_iff.mp next)
      | typeError => cases next;exact .rejected (route_iff.mp path)
      | throwValue => cases next;exact .thrown (route_iff.mp path)
  · intro proof
    cases proof with
    | result path step =>
      rw [run,route_iff.mpr path]
      exact write_iff.mpr step
    | rejected path | thrown path => rw [run,route_iff.mpr path];rfl

theorem Executes.unique {v : End S}
    (a : Executes ops h c xs out) (b : Executes ops h c xs v) : out = v :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

end JsProof.Objects.Iteration.ArrayOf
