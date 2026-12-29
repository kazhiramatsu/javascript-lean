import Test262IteratorProxyBatchCalls

/-! Calls on the helper all use the same receiver. The statements before
the assertion ignore their result. The last statement alone reads done.
The expected log includes the independently read second pair slot. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProxyBatch
open Objects Values
open IteratorPlan (staticRead static_get)
open IteratorTrace (Memory Cell)
open IteratorResult (doneKey)
open IteratorConsumer (resume Resumed resumed)
open GeneratorMeta (V guarded)
open Assignment.Closing (Hooks)
open IteratorTrap (Graph)

def Read (h : Memory) (i : ObjectId) (k : Key) (v : V) :=
  ∀ op : Calls Cell, Get op h i k (.object i) h.nodes.length (.normal v,h)

def requests (ops : Hooks Cell) (id : ObjectId) : Nat → Memory → Option Memory
  | 0,h => do
    let (.normal (.object j),t) ← resume ops h id .next [] | none
    guard (decide (staticRead t j doneKey = some (.primitive (.flag true))))
    return t
  | n+1,h => do
    let (.normal _,t) ← resume ops h id .next [] | none
    requests ops id n t

inductive Requested (ops : Hooks Cell) (id : ObjectId) : Nat → Memory → Memory → Prop where
  | last : Resumed ops h id .next (.normal (.object j),t) →
      Read t j doneKey (.primitive (.flag true)) → Requested ops id 0 h t
  | ignore : Resumed ops h id .next (.normal v,t) → Requested ops id k t u →
      Requested ops id (k+1) h u

theorem requested {ops id n h u} (ok : requests ops id n h = some u) :
    Requested ops id n h u := by
  induction n generalizing h with
  | zero =>
    rw [requests] at ok
    obtain ⟨_,ran,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next eq =>
      cases eq
      obtain ⟨_,test,last⟩ := Assign.bind_some_iff.mp rest
      cases last
      exact .last (resumed ran) (static_get (of_decide_eq_true (guarded test)))
    · cases rest
  | succ k ih =>
    rw [requests] at ok
    obtain ⟨_,ran,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next eq =>
      cases eq
      exact .ignore (resumed ran) (ih rest)
    · cases rest

def setup (p : Program) (cls : ObjectId) (q : Pair) (h : Memory) :
    Option (Graph × ObjectId × Memory) := do
  let (g,t) ← source h cls p.initial
  guard (decide (staticRead t q.pair (Assign.indexKey 0) = some (.object q.arrow)))
  let (j,u) ← begin g p.limit q.item.action t
  guard (decide (staticRead u q.pair (Assign.indexKey 1) = some (.primitive (.text q.item.label))))
  return (g,j,u)

def Started (p : Program) (cls : ObjectId) (q : Pair) (h : Memory) (g : Graph)
    (j : ObjectId) (u : Memory) :=
  ∃ t, Created h cls p.initial g t ∧ Read t q.pair (Assign.indexKey 0) (.object q.arrow) ∧
    Began g p.limit q.item.action t j u ∧
    Read u q.pair (Assign.indexKey 1) (.primitive (.text q.item.label))

theorem started {p cls q h g j u} (ok : setup p cls q h = some (g,j,u)) :
    Started p cls q h g j u := by
  obtain ⟨⟨g',t⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,slot,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨j',u'⟩,called,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,name,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨t,created made,static_get (of_decide_eq_true (guarded slot)),began called,
    static_get (of_decide_eq_true (guarded name))⟩

def expected (p : Program) (q : Pair) := p.front ++ q.item.label ++ p.back

def trial (p : Program) (cls : ObjectId) (q : Pair) (h : Memory) : Option Memory := do
  let (g,j,u) ← setup p cls q h
  let v ← requests (hooks g p.limit q.item.action) j p.requests u
  guard (decide (IteratorProxyField.joined v g.relay.log p.separator = some (expected p q)))
  return v

def Trial (p : Program) (cls : ObjectId) (q : Pair) (h v : Memory) :=
  ∃ g j u, Started p cls q h g j u ∧
    Requested (hooks g p.limit q.item.action) j p.requests u v ∧
    IteratorProxyField.Joined v g.relay.log p.separator (expected p q)

theorem trial_ok {p cls q h v} (ok : trial p cls q h = some v) : Trial p cls q h v := by
  unfold trial at ok
  obtain ⟨⟨g,j,u⟩,start,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨t,ran,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,same,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨g,j,u,started start,requested ran,IteratorProxyField.joined_ok
    (of_decide_eq_true (guarded same))⟩

end JsProof.Test262.IteratorProxyBatch
