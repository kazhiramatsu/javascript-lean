import ObjectCallSequence

/-!
ECMA-262 (2025) §13.3.5.1.1. EvaluateNew captures the value of the constructor, evaluates every argument in order and only then tests IsConstructor. For direct new, the captured function is also NewTarget. Invalid construction returns the post-argument heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000

namespace JsProof.Objects.CallSequence
open Compound (chain Flow chain_iff)

structure Constructors (S : Type) where
  enabled : Heap S → ObjectId → Bool
  build : Heap S → ObjectId → List Value → ObjectId → Option (Outcome S ObjectId)

variable {S : Type}

def allocate (ops : Constructors S) (h : Heap S) (xs : List Value) :
    Value → Option (Outcome S ObjectId)
  | .object id => if ops.enabled h id then ops.build h id xs id else some (.typeError,h)
  | _ => some (.typeError,h)

inductive Allocated (ops : Constructors S) (h : Heap S) (xs : List Value) :
    Value → Outcome S ObjectId → Prop where
  | blocked : (∀ id, x = .object id → ops.enabled h id = false) →
      Allocated ops h xs x (.typeError,h)
  | built {id : ObjectId} : ops.enabled h id = true → ops.build h id xs id = some out →
      Allocated ops h xs (.object id) out

def construct (ops : Constructors S) (h : Heap S) (read : Action S Value)
    (args : List (Argument S)) :=
  chain (read h) fun x t => chain (collect t [] args) fun vs u => allocate ops u vs x

def Constructed (ops : Constructors S) (h : Heap S) (read : Action S Value)
    (args : List (Argument S)) (out : Outcome S ObjectId) :=
  Flow (read h) (fun x t result => Flow (collect t [] args)
    (fun vs u last => Allocated ops u vs x last) result) out

variable {ops : Constructors S} {h t u : Heap S} {out : Outcome S ObjectId}
  {read : Action S Value} {args : List (Argument S)} {xs : List Value} {x : Value}

theorem allocate_iff : allocate ops h xs x = some out ↔ Allocated ops h xs x out := by
  constructor
  · intro ok
    cases x with
    | object id =>
      rw [allocate] at ok
      cases yes : ops.enabled h id with
      | true => rw [yes] at ok; exact .built yes ok
      | false =>
        rw [yes] at ok
        cases ok
        exact .blocked (fun _ eq => by cases eq; exact yes)
    | _ => cases ok; exact .blocked (fun _ eq => by cases eq)
  · intro spec
    cases spec with
    | blocked bad =>
      cases x with
      | object i => rw [allocate,bad i rfl]; rfl
      | _ => rfl
    | built yes run => rw [allocate,yes]; exact run

theorem construct_iff : construct ops h read args = some out ↔ Constructed ops h read args out :=
  chain_iff fun _ _ _ => chain_iff fun _ _ _ => allocate_iff

theorem captured {id} (captured : read h = some (.normal (.object id),t))
    (values : Collected t [] args (.normal xs,u))
    (enabled : ops.enabled u id = true) (built : ops.build u id xs id = some out) :
    construct ops h read args = some out :=
  construct_iff.mpr (.normal captured (.normal (collect_iff.mpr values) (.built enabled built)))

theorem rejected (captured : read h = some (.normal x,t))
    (values : Collected t [] args (.normal xs,u))
    (bad : ∀ id, x = .object id → ops.enabled u id = false) :
    construct ops h read args = some (.typeError,u) :=
  construct_iff.mpr (.normal captured (.normal (collect_iff.mpr values) (.blocked bad)))

theorem constructorThrow {e} (failure : read h = some (.throwValue e,t))
    (ops : Constructors S) (args : List (Argument S)) :
    construct ops h read args = some (.throwValue e,t) :=
  construct_iff.mpr (.thrown failure)

theorem argumentThrow {e} (captured : read h = some (.normal x,t))
    (failure : Collected t [] args (.throwValue e,u))
    (ops : Constructors S) (rest : List (Argument S)) :
    construct ops h read (args ++ rest) = some (.throwValue e,u) :=
  construct_iff.mpr (.normal captured (.thrown (collect_iff.mpr (thrown_skips failure rest))))

theorem newTarget {i} (ok : Constructed ops h read args (.normal i,u)) :
    ∃ id t vs s, read h = some (.normal (.object id),t) ∧
      Collected t [] args (.normal vs,s) ∧ ops.enabled s id = true ∧
      ops.build s id vs id = some (.normal i,u) := by
  cases ok with
  | normal got effects =>
    cases effects with
    | normal done result =>
      cases result with
      | built active made => exact ⟨_,_,_,_,got,collect_iff.mp done,active,made⟩

end JsProof.Objects.CallSequence
