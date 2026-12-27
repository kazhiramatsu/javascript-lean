import Test262AsyncPromisePrototypeSlot
import Test262AsyncPromiseOrderPost

/-!
Prototype lookup and the projected PromiseMethod Then view. The temporary view disappears after the synchronous resolver call. The captured callable, pending slot and job remain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromisePrototype
open PromiseMethod (World Pair)
open Async (bind_some)

def hidden := Objects.Descriptor.accessor (some getter) none false true
def visible := Objects.Descriptor.fresh (.object method)

def configured (d : Objects.Descriptor) := initial.setNode proto (blank.put thenKey d)
def prepared (d : Objects.Descriptor) := ((configured d).setNode source vacant).setNode result vacant

def access := Invocation.mk getter (.object result) []
def afterGetter := { prepared hidden with extra := [access] }

set_option maxRecDepth 8000 in
set_option exponentiation.threshold 4096 in
theorem getter_configured : installGetter initial = some (configured hidden) := rfl

theorem method_configured : writeMethod initial = some (configured visible) := rfl

theorem data_read :
    get (prepared visible) result thenKey = some (.normal (.object method),prepared visible) := rfl

theorem inherited_exception :
    get (prepared hidden) result thenKey = some (.throwValue (.object sentinel),afterGetter) := rfl

theorem removed {h t : Heap} (ok : removeThen h = some t) : t.extra = h.extra ∧
    (∃ o d, h.node proto = some o ∧ o.own thenKey = some d ∧ d.configurable = true ∧
      t.node proto = some (o.erase thenKey) ∧ (o.erase thenKey).own thenKey = none) ∧
    ∀ id, id ≠ proto → t.node id = h.node id := by
  unfold removeThen at ok
  obtain ⟨o,node,ok⟩ := bind_some ok
  obtain ⟨d,present,ok⟩ := bind_some ok
  obtain ⟨config,ok⟩ := AsyncPromiseIter.guardSome ok
  cases ok
  exact ⟨rfl,⟨o,d,node,present,config,Objects.Heap.node_setNode node _,
    Objects.Object.own_erase _ _⟩,fun _ ne => Objects.Heap.node_setNode_other _ ne _⟩

def captured := PromiseMethod.Method.custom [.invoke false (.read "value")]

inductive Pick where
  | absent | throwing | callable
  deriving Repr, DecidableEq

def Pick.view : Pick → PromiseMethod.Then
  | .absent => .none
  | .throwing => .accessor (.read "value")
  | .callable => .callable captured

def select (h : Heap) : Option (Pick × Heap) := do
  match ← get h result thenKey with
  | (.normal (.primitive .undef),t) => return (.absent,t)
  | (.normal (.object id),t) =>
    guard (id == method)
    return (.callable,t)
  | (.throwValue (.object id),t) =>
    guard (id == sentinel)
    return (.throwing,t)
  | _ => none

def plainHeap := (initial.setNode source vacant).setNode result vacant
def changedLog := { plainHeap with extra := [access] }

theorem read_before_delete :
    select (prepared visible) = some (.callable,prepared visible) ∧
    removeThen (prepared visible) = some plainHeap ∧
    select plainHeap = some (.absent,plainHeap) := ⟨rfl,rfl,rfl⟩

theorem throw_before_delete :
    select (prepared hidden) = some (.throwing,afterGetter) ∧
    removeThen afterGetter = some changedLog ∧
    select changedLog = some (.absent,changedLog) := ⟨rfl,rfl,rfl⟩

def project (w : World) (p : Pick) : World :=
  PromiseMethod.install w (.object result) p.view

theorem projected (w : World) (p : Pick) :
    (project w p).getThen (.object result) = p.view := rfl

def dropView (w v : World) := { v with methods := w.methods }

theorem method_capture {w : World} {cap : Pair}
    (unused : w.claimed.contains cap.token = false) :
    ∃ v, (project w .callable).attempt cap (.fulfilled (.object result)) = some v ∧
      let t := dropView w v
      t.tasks.lookup cap.dest = w.tasks.lookup cap.dest ∧
      t.tasks.queue = w.tasks.queue ++ [PromiseMethod.deferredJob cap.dest (.object result) captured] ∧
      t.trace = w.trace ++ [.claim cap (.fulfilled (.object result)),.get (.object result),
        .deferred cap.dest (.object result)] ∧
      ∀ later, t.attempt cap later = some t := by
  obtain ⟨v,called,waiting,queue,events,_⟩ :=
    PromiseMethod.callable_then (s := project w .callable) (cap := cap)
      (v := .object result) unused rfl (by intro eq; cases eq) (projected w .callable)
  exact ⟨v,called,waiting,queue,events,fun later =>
    PromiseMethod.ignored (s := dropView w v) (PromiseMethod.committed (t := v) called) later⟩

theorem thrown_value {w : World} {cap : Pair}
    (unused : w.claimed.contains cap.token = false)
    (saved : w.read "value" = some (.object sentinel)) :
    let b := project w .throwing
    let t := (b.claim cap (.fulfilled (.object result))).log (.get (.object result))
    b.attempt cap (.fulfilled (.object result)) = t.settle cap.dest (.rejected (.object sentinel)) := by
  intro b t
  apply PromiseMethod.getter_throws (s := b) (v := .object result) (x := .read "value") unused rfl
    (by intro eq; cases eq) (projected w .throwing)
  have read : t.read "value" = some (.object sentinel) := saved
  change (t.read "value" >>= _) = _
  rw [read]
  rfl

end JsProof.Test262.AsyncPromisePrototype
