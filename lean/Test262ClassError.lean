import Test262ClassPrivate

/- The pinned sta.js constructor assigns message || "" to the new
   receiver and inherits its constructor from Test262Error.prototype.
   Materialize these two otherwise inaccessible identities at first use.
   assert.throws in assert.js checks identity through .constructor. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes
open Values Objects

def constructorKey := Key.string ((bytes "constructor").map Char.toNat)
def prototypeKey := Key.string ((bytes "prototype").map Char.toNat)
def messageKey := Key.string ((bytes "message").map Char.toNat)

def errorPrototype (ctor : ObjectId) : Object :=
  {properties := [(constructorKey,.data (.object ctor) true false true)]}

def errorConstructor (proto : ObjectId) : Object :=
  {properties := [(prototypeKey,.data (.object proto) true false false)]}

def errorInstance (proto : ObjectId) (message : Text) : Object :=
  {prototype := some proto,properties := [(messageKey,.fresh (.primitive (.text message)))]}

def ensureErrorClass (h : Store) : (ObjectId × ObjectId) × Store :=
  match h.extra.errorClass with
  | some ids => (ids,h)
  | none =>
    let ctor := h.nodes.length
    let proto := ctor + 1
    let (_,first) := h.allocate (errorConstructor proto)
    let (_,second) := first.allocate (errorPrototype ctor)
    let ids := (ctor,proto)
    (ids,{second with extra := {second.extra with errorClass := some ids}})

def throwHarness (h : Store) (message : Text) : Computed :=
  let ((_,proto),ready) := ensureErrorClass h
  let (id,result) := ready.allocate (errorInstance proto message)
  (.throwValue (.object id),result)

def isHarnessError (h : Store) : Objects.Completion Unit → Bool
  | .throwValue (.object id) =>
    match h.extra.errorClass, search h id constructorKey h.nodes.length with
    | some (ctor,_),some (some ⟨_,.data (.object actual) ..⟩) => decide (ctor = actual)
    | _, _ => false
  | _ => false

def HarnessException (h : Store) (c : Objects.Completion Unit) : Prop :=
  ∃ id ctor proto owner w e d,
    c = .throwValue (.object id) ∧ h.extra.errorClass = some (ctor,proto) ∧
    search h id constructorKey h.nodes.length =
      some (some ⟨owner,.data (.object ctor) w e d⟩)

theorem recognized_iff (h : Store) (c : Objects.Completion Unit) :
    isHarnessError h c = true ↔ HarnessException h c := by
  constructor
  · intro ok
    unfold isHarnessError at ok
    split at ok
    · split at ok
      · rename_i id ctor proto owner actual w e d ids found
        have eq : ctor = actual := of_decide_eq_true ok
        subst actual
        exact ⟨_,_,_,_,_,_,_,rfl,ids,found⟩
      · cases ok
    · cases ok
  · rintro ⟨id,ctor,proto,owner,w,e,d,rfl,ids,found⟩
    simp only [isHarnessError,ids,found,decide_true]

theorem throw_fresh (h : Store) (message : Text) :
    ∃ ctor proto ready id after,
      ensureErrorClass h = ((ctor,proto),ready) ∧
      throwHarness h message = (.throwValue (.object id),after) ∧
      ready.node id = none ∧ after.node id = some (errorInstance proto message) ∧
      after.extra.errorClass = some (ctor,proto) ∧
      after.extra.cell = h.extra.cell ∧ (∀ a, findSlot after a = findSlot h a) := by
  have fields : (ensureErrorClass h).2.extra.errorClass = some (ensureErrorClass h).1 ∧
      (ensureErrorClass h).2.extra.cell = h.extra.cell ∧
      (ensureErrorClass h).2.extra.slots = h.extra.slots := by
    cases ids : h.extra.errorClass <;> simp only [ensureErrorClass,ids]
    all_goals exact ⟨by first | rfl | trivial,by first | rfl | trivial,by first | rfl | trivial⟩
  unfold throwHarness
  cases link : ensureErrorClass h with
  | mk pair ready =>
    obtain ⟨ctor,proto⟩ := pair
    rw [link] at fields
    obtain ⟨ids,cell,slots⟩ := fields
    refine ⟨ctor,proto,ready,_,_,rfl,rfl,Heap.allocate_fresh ready (errorInstance proto message),
      Heap.node_allocate ready (errorInstance proto message),ids,cell,?_⟩
    intro a
    exact congrArg (lookup a) slots

end JsProof.Test262.Classes
