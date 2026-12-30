import Test262StringSplitConstructCapture

/-! Both gates are checked. The earlier edition may allocate a
temporary wrapper while getting the hook on a primitive separator.
Compare dense results separately on the resulting two heaps. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringSplitConstruct
open Objects
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open StringSplit (splitFn splitKey)

open Strings.Protocol (Edition)
open StringSplitOrder (uint)

def input (x : Captured) (s : Text) : Strings.Protocol.Input :=
  ⟨.split,.object x.owner,text s,.undef⟩

def apply (ed : Edition) (x : Captured) (h : World) (s : Text) : Option (List Text × World) := do
  let (.normal f,t) ← StringSplit.lookup h (.object x.owner) splitKey | none
  guard (decide (f = splitFn))
  let (.normal none,u) ← Strings.Protocol.run ed (library x) (input x s) t | none
  let (tr,.normal fields) ← Strings.SplitOrder.run uint (ops x) u (.object x.owner)
    (text s) .undef | none
  return (fields,tr.heap)

def Applied (ed : Edition) (x : Captured) (h : World) (s : Text) (xs : List Text) (v : World) :=
  ∃ t u tr, StringSplit.Lookup h splitKey splitFn (.object x.owner) t ∧
    Strings.Protocol.Executed ed (library x) (input x s) t (.normal none,u) ∧
    Strings.SplitOrder.Executed uint (ops x) u (.object x.owner) (text s) .undef tr
      (.normal xs) ∧ v = tr.heap

theorem applied (ok : apply ed x h s = some (xs,v)) : Applied ed x h s xs v := by
  obtain ⟨_,look,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next f t =>
    obtain ⟨_,right,tail⟩ := Assign.bind_some_iff.mp rest
    have same := of_decide_eq_true (GeneratorMeta.guarded right)
    subst f
    obtain ⟨_,gate,more⟩ := Assign.bind_some_iff.mp tail
    split at more
    next u =>
      obtain ⟨_,exec,done⟩ := Assign.bind_some_iff.mp more
      split at done
      next =>
        cases done
        exact ⟨t,u,_,StringSplit.looked look,Strings.Protocol.run_iff.mp gate,
          Strings.SplitOrder.execute_iff.mp exec,rfl⟩
      next => cases done
    next => cases more
  next => cases rest

def compare (h : World) (xs want : List Text) : Option World := do
  let o ← Arrays.literal (some 1) (StringSplit.slots xs)
  let (i,t) := h.allocate o
  RegExpGroupView.checkArray t i (want.map Datum.text)

def Compared (h : World) (xs want : List Text) (u : World) :=
  ∃ o i t, h.allocate o = (i,t) ∧ h.node i = none ∧ t.node i = some o ∧ StringSplit.Dense o xs ∧
    RegExpGroupView.ComparedTo t i (want.map Datum.text) u

theorem compared (ok : compare h xs want = some u) : Compared h xs want u := by
  unfold compare at ok
  obtain ⟨o,dense,checked⟩ := Assign.bind_some_iff.mp ok
  exact ⟨o,_,_,rfl,h.allocate_fresh o,h.node_allocate o,StringSplit.dense dense,
    RegExpGroupView.compared checked⟩

end JsProof.Test262.StringSplitConstruct
