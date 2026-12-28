import Test262IteratorPropsAccessor
import ObjectExoticPrimitive

/-!
The expression sentinel + literal passes through the ordinary
ToPrimitive fallback for a plain empty object. The setter sees
the original sentinel value, not the computed string already in
the receiver. The inherited case writes through the frozen accessor.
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

def object : Object := {prototype := some root}

def sentinel (h : Memory) : Option Text → V × Memory
  | some txt => (.primitive (.text txt),h)
  | none =>
    let (i,t) := h.allocate object
    (.object i,t)

def conversion : Conversion.Operations Cell where
  get h i k := do return (.normal (← dataRead h i k),h)
  callable _ | .object i => i == toStringFn || i == valueOfFn
             | _ => false
  call h fn self args := do
    let .object i := self | none
    guard (decide (h.node i = some object))
    guard args.isEmpty
    if fn = .object valueOfFn then return (.normal self,h)
    guard (decide (fn = .object toStringFn))
    return (.normal (str "[object Object]"),h)

def concatenate (h : Memory) (v : V) (label : Text) : Option (V × Memory) := do
  let (.normal (.primitive (.text s)),t) ← Conversion.Exotic.run conversion
    Symbols.Constant.toPrimitive.id h none v | none
  return (.primitive (.text (s ++ label)),t)

theorem concatenated {h v label w t} (ok : concatenate h v label = some (w,t)) :
    ∃ s, Conversion.Exotic.Converts conversion Symbols.Constant.toPrimitive.id h none v
      (.normal (.primitive (.text s)),t) ∧ w = .primitive (.text (s ++ label)) := by
  obtain ⟨⟨status,u⟩,ran,rest⟩ := unpack ok
  cases status with
  | normal value =>
    cases value with
    | primitive d =>
      cases d with
      | text s =>
        cases rest
        exact ⟨s,Conversion.Exotic.run_iff.mp ran,rfl⟩
      | _ => cases rest
    | _ => cases rest
  | _ => cases rest

def child (s : Site) (h : Memory) (v : V) : Option Memory := do
  let (i,t) := h.allocate {prototype := some iterProto}
  let u ← freeze t
  let (.normal true,z) ← set (call s) u i s.key v (.object i) u.nodes.length | none
  guard (!(data z).invalid)
  guard (decide (staticRead z i s.key = some v))
  return z

theorem child_write {s h v z} (ok : child s h v = some z) :
    ∃ i t u, h.allocate {prototype := some iterProto} = (i,t) ∧
      Integrity.apply Integrity.ordinary t (.object iterProto) (.set .frozen) =
        some (.normal (.object iterProto),u) ∧
      Set (call s) u i s.key v (.object i) u.nodes.length (.normal true,z) ∧
      Get (call s) z i s.key (.object i) z.nodes.length (.normal v,z) := by
  obtain ⟨u,froze,rest⟩ := unpack ok
  obtain ⟨⟨status,t⟩,ran,rest⟩ := unpack rest
  cases status with
  | normal b =>
    cases b with
    | true =>
      obtain ⟨_,_,rest⟩ := unpack rest
      obtain ⟨_,got,eq⟩ := unpack rest
      cases eq
      exact ⟨_,_,u,rfl,(frozen froze).1,set_iff.mpr ran,
        IteratorPlan.static_get (of_decide_eq_true (guarded got)) _⟩
    | false => cases rest
  | _ => cases rest

def existing (s : Site) (h : Memory) (v : V) (label : Text) : Option Memory := do
  let (i,t) := h.allocate object
  let (old,u) ← concatenate t v label
  let receiver ← u.node i
  guard (decide (receiver = object))
  let own := u.setNode i (receiver.put s.key (.fresh old))
  let (.normal _,z) ← some (call s s.setter (.object i) [v] own) | none
  guard (!(data z).invalid)
  guard (decide (staticRead z i s.key = some v))
  return z

theorem existing_write {s h v label z} (ok : existing s h v label = some z) :
    ∃ i t old u w, h.allocate object = (i,t) ∧ concatenate t v label = some (old,u) ∧
      u.node i = some object ∧
      Iteration.Setter.invoke (IteratorStream.call ordinary)
        (u.setNode i (object.put s.key (.fresh old))) iterProto s.key v (.object i) =
          some (.normal w,z) ∧
      Get (call s) z i s.key (.object i) z.nodes.length (.normal v,z) := by
  obtain ⟨⟨old,u⟩,value,rest⟩ := unpack ok
  obtain ⟨receiver,node,rest⟩ := unpack rest
  obtain ⟨_,fresh,tail⟩ := unpack rest
  have eq : receiver = object := of_decide_eq_true (guarded fresh)
  cases eq
  let id := (h.allocate object).1
  let own := u.setNode id (object.put s.key (.fresh old))
  obtain ⟨⟨exit,t⟩,event,tail⟩ := unpack tail
  have called : call s s.setter (.object id) [v] own = (exit,t) := Option.some.inj event
  cases exit with
  | normal w =>
    obtain ⟨_,valid,rest⟩ := unpack tail
    obtain ⟨_,read,eq⟩ := unpack rest
    cases eq
    have live := IteratorTrace.false_of_guard valid
    rw [setter] at called
    have ok' : (data (IteratorStream.completed own (Iteration.Setter.invoke
        (IteratorStream.call ordinary) own iterProto s.key v (.object id))).2).invalid = false := by
      rw [called];exact live
    exact ⟨id,_,old,u,w,rfl,value,node,(IteratorStream.complete_ok ok').trans
      (congrArg some called),IteratorPlan.static_get (of_decide_eq_true (guarded read)) _⟩
  | _ => cases tail

def write (w : Write) : Option Memory := do
  let h ← discover false
  let (v,t) := sentinel h w.sentinel
  let h ← load w.site t
  let h ← verify w.site h w.first
  let h ← test w.site h w.bad
  let h ← verify w.site h w.afterTrials
  let h ← child w.site h v
  let h ← verify w.site h w.afterChild
  let h ← existing w.site h v w.label
  verify w.site h w.afterOwn

theorem order {w z} (ok : write w = some z) :
    ∃ h v t a b c d e f g, discover false = some h ∧ sentinel h w.sentinel = (v,t) ∧
      load w.site t = some a ∧ verify w.site a w.first = some b ∧ Rejected w.site b w.bad c ∧
      verify w.site c w.afterTrials = some d ∧ child w.site d v = some e ∧
      verify w.site e w.afterChild = some f ∧ existing w.site f v w.label = some g ∧
      verify w.site g w.afterOwn = some z := by
  obtain ⟨h,init,rest⟩ := unpack ok
  obtain ⟨a,opened,rest⟩ := unpack rest
  obtain ⟨b,one,rest⟩ := unpack rest
  obtain ⟨c,bad,rest⟩ := unpack rest
  obtain ⟨d,two,rest⟩ := unpack rest
  obtain ⟨e,created,rest⟩ := unpack rest
  obtain ⟨f,three,rest⟩ := unpack rest
  obtain ⟨g,updated,four⟩ := unpack rest
  exact ⟨h,_,_,a,b,c,d,e,f,g,init,rfl,opened,one,rejected bad,two,created,three,updated,four⟩

end Accessor
end JsProof.Test262.IteratorProps
