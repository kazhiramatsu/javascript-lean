import Test262StringPoison

/-! Install a function-valued {value: f} descriptor on an ordinary
target. The attribute object precedes its function value in allocation
order. Non-writable and non-enumerable defaults are checked on the
resulting own data property. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringReplacer
open Objects
open StringScripts (World proto)
open PrimitiveHome (key)
open StringPoison (Frame)

def pair (h : World) : ObjectId × ObjectId × World :=
  let (a,t) := h.allocate (proto 0)
  let (f,u) := t.allocate {}
  (a,f,u.setNode a (proto 0 [(key "value",.fresh (.object f))]))

theorem ordered (h : World) :
    (pair h).1 = h.nodes.length ∧ (pair h).2.1 = h.nodes.length + 1 ∧
    (pair h).1 ≠ (pair h).2.1 := by
  have len : (pair h).2.1 = h.nodes.length + 1 :=
    List.length_append (as := h.nodes) (bs := [proto 0])
  exact ⟨rfl,len,by rw [len]; exact Nat.ne_of_lt (Nat.lt_succ_self _)⟩

def install (s : Frame) (i : ObjectId) (k : Key) : Option (ObjectId × Frame) := do
  let (a,f,t) := pair s.heap
  let (.normal (.object j),u) ← Objects.Properties.defineProperty .object
    (StringFlags.hooks s.realm.scope) t 3 (.object i) k (.object a) | none
  if i = j then
    let o ← u.node i
    if o.own k = some (.data (.object f) false false false) then return (f,s.put u) else none
  else none

def Installed (s : Frame) (i : ObjectId) (k : Key) (f : ObjectId) (u : Frame) :=
  let a := (pair s.heap).1
  let fn := (pair s.heap).2.1
  let h := (pair s.heap).2.2
  fn = f ∧ a ≠ f ∧
  ∃ (d : Objects.Properties.Fields) (t : World) (before after : Object),
    Objects.Properties.toDescriptor (StringFlags.hooks s.realm.scope)
      h 3 (.object a) = some (.normal d,t) ∧ d.valid = true ∧
    t.node i = some before ∧ Objects.Properties.Applied before k d after ∧
    u = s.put (t.setNode i after) ∧ u.heap.node i = some after ∧
    after.own k = some (.data (.object f) false false false) ∧
    after.prototype = before.prototype ∧ ∀ q, q ≠ k → after.own q = before.own q

theorem installed (ok : install s i k = some (f,u)) : Installed s i k f u := by
  unfold install at ok
  dsimp only at ok
  obtain ⟨_,hit,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next j h =>
    split at rest
    next eq =>
      subst j
      obtain ⟨o,node,finish⟩ := Assign.bind_some_iff.mp rest
      split at finish
      next prop =>
        cases finish
        obtain ⟨d,t,before,after,desc,valid,old,applied,stored,put⟩ :=
          Objects.Properties.successful_definition (hooks := StringFlags.hooks s.realm.scope)
            (h := (pair s.heap).2.2) (fuel := 3) (v := .object (pair s.heap).1) (k := k) hit
        cases Option.some.inj (node.symm.trans stored)
        exact ⟨rfl,(ordered s.heap).2.2,d,t,before,o,desc,valid,old,applied,
          congrArg s.put put,node,prop,applied.frame.1,applied.frame.2.2⟩
      next => cases finish
    next => cases rest
  next => cases rest

end JsProof.Test262.StringReplacer
