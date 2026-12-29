import Test262IteratorProposalDirectProofs

/-! A fresh literal with an effectful next getter and optional return
method. Both use Array.prototype.push on the same lexical array.
Only the function returned by the getter can advance the receiver. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalOrder
open Objects
open Values (Text)
open IteratorTrace (Memory Cell Response root data stuck)
open IteratorMapped (push Pushed pushed)
open IteratorShape (ordinaryFunction)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (returnKey)
open GeneratorMeta (V)

structure Effects where
  read : Text
  close : Option Text
  deriving Repr, Lean.ToExpr

structure Target where
  iterator : ObjectId
  log : ObjectId
  getter : ObjectId
  close : Option ObjectId
  next : ObjectId

def object (getter : ObjectId) (close : Option ObjectId) : Object :=
  let desc := Descriptor.accessor (some getter) none true true
  let props := match close with
    | none => []
    | some id => [(returnKey,Descriptor.fresh (.object id))]
  {prototype := some root,properties := (nextKey,desc)::props}

def literal (h : Memory) (log : ObjectId) (e : Effects) : Target × Memory :=
  let (getter,t) := h.allocate ordinaryFunction
  let (close,u) := match e.close with
    | none => (none,t)
    | some _ =>
      let (id,s) := t.allocate ordinaryFunction
      (some id,s)
  let (i,z) := u.allocate (object getter close)
  (⟨i,log,getter,close,z.nodes.length⟩,z)

theorem receiver (h : Memory) (log : ObjectId) (e : Effects) :
    let (a,t) := literal h log e
    t.node a.iterator = some (object a.getter a.close) ∧ t.node a.next = none := by
  obtain ⟨read,close⟩ := e
  cases close <;> exact ⟨Heap.node_allocate _ _,Heap.allocate_fresh _ ordinaryFunction⟩

def acquire (a : Target) (h : Memory) (tag : Text) : Response :=
  match push h a.log [.primitive (.text tag)] with
  | none => stuck h
  | some t =>
    let (id,u) := t.allocate ordinaryFunction
    if id = a.next then (.normal (.object id),u) else stuck u

def release (a : Target) (h : Memory) (tag : Text) : Response :=
  match push h a.log [.primitive (.text tag)] with
  | none => stuck h
  | some t => IteratorProposalSteps.objectResult t []

def hooks (a : Target) (e : Effects) : Assignment.Closing.Hooks Cell where
  callable _ id := id == a.next || decide (a.close = some id)
  call id self args h :=
    if self = .object a.iterator ∧ args = [] then
      if id = a.getter then acquire a h e.read
      else if a.close = some id then
        match e.close with
        | some tag => release a h tag
        | none => stuck h
      else if id = a.next then
        IteratorProposalSteps.objectResult h [(doneKey,.fresh (.primitive (.flag true))),
          (valueKey,.fresh .undef)]
      else stuck h
    else stuck h

theorem acquired {a h tag}
    (valid : (data (acquire a h tag).2).invalid = false) :
    ∃ t u, Pushed h a.log [.primitive (.text tag)] t ∧
      t.allocate ordinaryFunction = (a.next,u) ∧ t.node a.next = none ∧
      acquire a h tag = (.normal (.object a.next),u) := by
  unfold acquire at valid ⊢
  cases done : push h a.log [.primitive (.text tag)] with
  | none => rw [done] at valid; cases valid
  | some t =>
    rw [done] at valid
    dsimp only at valid ⊢
    cases cmp : decide ((t.allocate ordinaryFunction).1 = a.next) with
    | false =>
      rw [ite_eq_right (of_decide_eq_false cmp)] at valid
      cases valid
    | true =>
      have eq := of_decide_eq_true cmp
      rw [ite_eq_left eq]
      refine ⟨t,(t.allocate ordinaryFunction).2,pushed done,?_,?_,?_⟩
      · rw [← eq]
      · rw [← eq]
        exact t.allocate_fresh ordinaryFunction
      · rw [eq]

theorem released {a h tag}
    (valid : (data (release a h tag).2).invalid = false) :
    ∃ t, Pushed h a.log [.primitive (.text tag)] t ∧
      release a h tag = IteratorProposalSteps.objectResult t [] := by
  unfold release at valid ⊢
  cases done : push h a.log [.primitive (.text tag)] with
  | none => rw [done] at valid; cases valid
  | some t => exact ⟨t,pushed done,rfl⟩

end JsProof.Test262.IteratorProposalOrder
