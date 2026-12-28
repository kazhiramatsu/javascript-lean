import ObjectResourceCall

/-! ECMA-262 draft §§7.5.4, 20.5.8. Each additional throw wraps the
previous exception, with the newest error under "error". The pending
non-throw completion can carry e.g. a return value or a labelled break. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Resources

def errorKey : Key := .string [101,114,114,111,114]
def suppressedKey : Key := .string [115,117,112,112,114,101,115,115,101,100]
def hidden (x : Value) := Descriptor.data x true false true

def wrapper (proto : ObjectId) (err prev : Value) : Object :=
  {prototype := some proto, properties := [(errorKey,hidden err),(suppressedKey,hidden prev)]}

variable {S A : Type}

def suppress (proto : ObjectId) (err prev : Value) (h : State S) :=
  let (i,t) := h.allocate (wrapper proto err prev)
  let u : State S := {t with extra := {t.extra with
    errorData := fun j => if j = i then true else t.extra.errorData j}}
  (i,u)

theorem suppressed (proto : ObjectId) (err prev : Value) (h : State S) :
    let (i,t) := suppress proto err prev h
    let obj := wrapper proto err prev
    h.node i = none ∧ t.node i = some obj ∧ t.extra.errorData i = true ∧
    obj.prototype = some proto ∧ obj.own errorKey = some (hidden err) ∧
    obj.own suppressedKey = some (hidden prev) ∧
    t.extra.stacks = h.extra.stacks ∧ t.extra.store = h.extra.store ∧
    (∀ j o, h.node j = some o → t.node j = some o ∧ t.extra.errorData j = h.extra.errorData j) := by
  let obj := wrapper proto err prev
  have fresh := h.allocate_fresh obj
  refine ⟨fresh,h.node_allocate obj,ite_eq_left rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro j o node
  have ne : j ≠ (h.allocate obj).1 := by
    intro eq
    rw [eq,fresh] at node
    cases node
  exact ⟨Heap.allocate_preserves node obj,ite_eq_right ne⟩

abbrev Pending (A : Type) := Except Value A

def combine (proto : ObjectId) (prior : Pending A) (call : Answer S) : Pending A × State S :=
  match call with
  | (.ok _,t) => (prior,t)
  | (.error err,t) =>
    match prior with
    | .ok _ => (.error err,t)
    | .error prev =>
      let (i,u) := suppress proto err prev t
      (.error (.object i),u)

theorem kept (proto : ObjectId) (prior : Pending A) (v : Value) (h : State S) :
    combine proto prior (.ok v,h) = (prior,h) := rfl

theorem single (proto : ObjectId) (a : A) (err : Value) (h : State S) :
    combine proto (.ok a) (.error err,h) = (.error err,h) := rfl

theorem nested (proto : ObjectId) (prev err : Value) (h : State S) :
    let (i,u) := suppress proto err prev h
    combine proto (.error prev : Pending A) (.error err,h) = (.error (.object i),u) := rfl

end JsProof.Objects.Resources
