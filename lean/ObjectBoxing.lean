import ObjectAssignBox

/-!
ECMA-262 (2025) §§7.1.18, 20.1.1.1 and 20.1.3.7.
Direct calls and direct construction share the ordinary Object algorithm.
With a distinct NewTarget the caller supplies the already resolved
prototype. Object.prototype.valueOf always applies ToObject to this.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Boxing

inductive Mode where
  | call
  | construct
  | derived (resolvedPrototype : ObjectId)
  | valueOf
  deriving Repr, DecidableEq, Lean.ToExpr

structure Realm (S : Type) where
  objectPrototype : ObjectId
  wrapperPrototype : Value → Option ObjectId
  remember : S → ObjectId → Value → S

variable {S : Type}

def Realm.ops (r : Realm S) : Assign.Ops S :=
  Assign.ordinary (fun _ _ _ h => (.typeError,h))
    (Assign.freshBox r.wrapperPrototype r.remember)

def direct (objectPrototype : ObjectId) : Value → Option ObjectId
  | .primitive .null | .primitive .undef => some objectPrototype
  | _ => none

def fresh (r : Realm S) (mode : Mode) (input : Value) : Option ObjectId :=
  match mode with
  | .call | .construct => direct r.objectPrototype input
  | .derived proto => some proto
  | .valueOf => none

abbrev Trace (S : Type) := Assign.Trace S ObjectId

def blank (proto : ObjectId) : Object := {prototype := some proto}

def allocated (h : Heap S) (proto : ObjectId) : Trace S :=
  let (id,t) := h.allocate (blank proto)
  ⟨.normal id,t,[]⟩

def run (r : Realm S) (h : Heap S) (mode : Mode) (input : Value) : Option (Trace S) :=
  match fresh r mode input with
  | some proto => some (allocated h proto)
  | none => (Assign.toObject input).run r.ops h

inductive Executes (r : Realm S) (h : Heap S) (mode : Mode) (v : Value) : Trace S → Prop where
  | new : fresh r mode v = some proto → Executes r h mode v (allocated h proto)
  | coercion : fresh r mode v = none → Assign.Executes r.ops h (Assign.toObject v) t →
      Executes r h mode v t

variable {r : Realm S} {h : Heap S} {mode : Mode} {v : Value} {t u : Trace S}

theorem run_iff : run r h mode v = some t ↔ Executes r h mode v t := by
  rw [run]
  constructor
  · intro ok
    cases branch : fresh r mode v with
    | some proto =>
      rw [branch] at ok
      cases ok
      exact .new branch
    | none =>
      rw [branch] at ok
      exact .coercion branch (Assign.run_iff.mp ok)
  · intro proof
    cases proof with
    | new branch => rw [branch]
    | coercion branch step =>
      rw [branch]
      exact Assign.run_iff.mpr step

theorem Executes.unique (a : Executes r h mode v t) (b : Executes r h mode v u) : t = u :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

theorem call_construct (r : Realm S) (h : Heap S) (v : Value) :
    run r h .call v = run r h .construct v := rfl

theorem direct_object (r : Realm S) (h : Heap S) (id : ObjectId) :
    run r h .call (.object id) = some ⟨.normal id,h,[]⟩ ∧
    run r h .construct (.object id) = some ⟨.normal id,h,[]⟩ ∧
    run r h .valueOf (.object id) = some ⟨.normal id,h,[]⟩ := ⟨rfl,rfl,rfl⟩

theorem distinct_target (r : Realm S) (h : Heap S) (proto : ObjectId) (v : Value) :
    run r h (.derived proto) v = some (allocated h proto) := rfl

theorem nullish (r : Realm S) (h : Heap S) {v : Value}
    (nullish : v = .undef ∨ v = .primitive .null) :
    run r h .call v = some (allocated h r.objectPrototype) ∧
    run r h .construct v = some (allocated h r.objectPrototype) ∧
    run r h .valueOf v = some ⟨.typeError,h,[]⟩ := by
  rcases nullish with rfl | rfl <;> exact ⟨rfl,rfl,rfl⟩

end JsProof.Objects.Boxing
