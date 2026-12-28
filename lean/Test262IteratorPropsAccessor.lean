import Test262IteratorPropsDispose
import ObjectIteratorSetter
import ObjectIntegrityOrdinary

/-!
ECMA-262 (2025) §§27.1.4.1 and 27.1.4.14. A direct setter call
and ordinary assignment both preserve a TypeError thrown by the
accessor, even in a non-strict Script. Freezing the home object
keeps the same getter and setter identities.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorProps
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (staticRead hidden iterProto iterCtor)
open IteratorTrace (Cell Memory Response data root)
open IteratorShape (ordinary fromId functionProto)
open GeneratorMeta (Probe ascii)
open IntrinsicOwn (Part)

namespace Accessor

def call (s : Site) : Calls Cell :=
  fun fn self args h =>
    if fn = s.getter then (.normal s.value,h)
    else if fn = s.setter then
      match args with
      | [v] => IteratorStream.completed h
          (Iteration.Setter.invoke (IteratorStream.call ordinary) h iterProto s.key v self)
      | _ => IteratorTrace.stuck h
    else IteratorTrace.stuck h

theorem detached (s : Site) (h : Memory) (receiver : V) :
    call s s.getter receiver [] h = (.normal s.value,h) := by
  unfold call
  rw [ite_eq_left rfl]

theorem setter (s : Site) (h : Memory) (receiver v : V) :
    call s s.setter receiver [v] h = IteratorStream.completed h
      (Iteration.Setter.invoke (IteratorStream.call ordinary) h iterProto s.key v receiver) := by
  have ne : s.setter ≠ s.getter := Nat.succ_ne_self s.getter
  unfold call
  rw [ite_eq_right ne,ite_eq_left rfl]

theorem direct_home (s : Site) (h : Memory) (v : V) :
    call s s.setter (.object iterProto) [v] h = (.typeError,h) := by
  rw [setter,Iteration.Setter.cannot_write_home];rfl

theorem direct_primitive (s : Site) (h : Memory) (d : Datum) (v : V) :
    call s s.setter (.primitive d) [v] h = (.typeError,h) := by
  rw [setter,Iteration.Setter.needs_object _ _ _ _ _ _ (fun _ impossible => by cases impossible)]
  rfl

def load (s : Site) (h : Memory) : Option Memory := do
  let (i,t) ← record h s
  guard (decide (staticRead t i Part.getter.key = some (.object s.getter)))
  guard (decide (staticRead t i Part.setter.key = some (.object s.setter)))
  return t

def expected : Expected → V
  | .literal d => .primitive d
  | .constructor => .object iterCtor

def verify (s : Site) (h : Memory) (q : Observation) : Option Memory := do
  let (.normal v,t) ← get (call s) h iterProto s.key (.object iterProto) h.nodes.length | none
  guard (!(data t).invalid)
  guard (decide (v = expected q.property))
  let (.normal w,z) := call s s.getter .undef [] t | none
  guard (decide (w = expected q.detached))
  return z

theorem observed {s h q z} (ok : verify s h q = some z) :
    Get (call s) h iterProto s.key (.object iterProto) h.nodes.length
      (.normal (expected q.property),z) ∧ s.value = expected q.detached := by
  obtain ⟨⟨exit,t⟩,read,rest⟩ := unpack ok
  cases exit with
  | normal v =>
    obtain ⟨_,_,rest⟩ := unpack rest
    obtain ⟨_,eq,tail⟩ := unpack rest
    have same : v = expected q.property := of_decide_eq_true (guarded eq)
    rw [detached] at tail
    change (do guard (decide (s.value = expected q.detached)); pure t) = some z at tail
    obtain ⟨_,hit,eq⟩ := unpack tail
    cases eq
    exact ⟨same ▸ get_iff.mpr read,of_decide_eq_true (guarded hit)⟩
  | _ => cases rest

def attempt (s : Site) (h : Memory) : Trial → Option Response
  | .callPrimitive d txt => some (call s s.setter (.primitive d) [.primitive (.text txt)] h)
  | .callHome txt => some (call s s.setter (.object iterProto) [.primitive (.text txt)] h)
  | .assignHome txt =>
    (set (call s) h iterProto s.key (.primitive (.text txt)) (.object iterProto)
      h.nodes.length).map (Outcome.map (fun _ => Value.undef))

theorem assignment_throw {s h txt z} (ok : attempt s h (.assignHome txt) = some (.typeError,z)) :
    Set (call s) h iterProto s.key (.primitive (.text txt)) (.object iterProto)
      h.nodes.length (.typeError,z) := by
  obtain ⟨⟨out,t⟩,ran,eq⟩ := Assign.map_some ok
  cases out <;> cases eq
  exact set_iff.mpr ran

def test (s : Site) : Memory → List Trial → Option Memory
  | h,[] => some h
  | h,x::xs => do
    let (.typeError,t) ← attempt s h x | none
    guard (!(data t).invalid)
    test s t xs

inductive Rejected (s : Site) : Memory → List Trial → Memory → Prop where
  | done : Rejected s h [] h
  | next : attempt s h x = some (.typeError,t) → (data t).invalid = false →
      Rejected s t xs z → Rejected s h (x::xs) z

theorem rejected {s h xs z} (ok : test s h xs = some z) : Rejected s h xs z := by
  induction xs generalizing h with
  | nil => cases ok;exact .done
  | cons x xs ih =>
    obtain ⟨⟨status,t⟩,ran,rest⟩ := unpack ok
    cases status with
    | typeError =>
      obtain ⟨_,valid,tail⟩ := unpack rest
      exact .next ran (IteratorTrace.false_of_guard valid) (ih tail)
    | _ => cases rest

def freeze (h : Memory) : Option Memory := do
  guard (decide (h.node iterProto = some (proto false)))
  return h.setNode iterProto (Integrity.protect .frozen (proto false))

theorem distinct : (proto false).Unique := by
  unfold Object.Unique
  decide +kernel

theorem frozen {h z} (ok : freeze h = some z) :
    Integrity.apply Integrity.ordinary h (.object iterProto) (.set .frozen) =
      some (.normal (.object iterProto),z) ∧
    ∀ s : Site, (z.node iterProto).bind (fun o => o.own s.key) =
      some (.accessor (some s.getter) (some s.setter) false false) := by
  obtain ⟨_,yes,eq⟩ := unpack ok
  have hit : h.node iterProto = some (proto false) := of_decide_eq_true (guarded yes)
  cases eq
  constructor
  · rw [Integrity.apply,Integrity.run_set hit distinct];rfl
  · intro s
    rw [Heap.node_setNode hit]
    cases s <;> rfl

end Accessor
end JsProof.Test262.IteratorProps
