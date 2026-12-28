import Test262IteratorPropsIdentity
import ObjectIteratorDispose
import ObjectCallbackFrames

/-!
Draft-only Iterator.prototype [ %Symbol.dispose% ]. The method is
resolved on the discovered iterator prototype. Its return callback
observes the length of a real arguments record and writes both named
global bindings before allocating its result.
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

namespace Disposal
open Assignment.Closing (Hooks returnKey)
open IteratorTrace (setLocal localValue stuck)
open ArrayCallback (argumentRecord argument_length indexValue)

def dummy : Hooks Cell :=
  ⟨IteratorStream.call ordinary,IteratorStream.callable ordinary⟩

def returned (expected : Datum) : Option Unit := do
  let h ← discover true
  let _ ← findMethod true h iterProto
  let (.normal v,t) ← Iteration.Dispose.run dummy h iterProto | none
  guard (!(data t).invalid)
  guard (decide (v = .primitive expected))

theorem returned_ok {expected} (ok : returned expected = some ()) :
    ∃ h t, discover true = some h ∧
      Iteration.Dispose.Disposed dummy h iterProto (.normal (.primitive expected),t) := by
  obtain ⟨h,got,rest⟩ := unpack ok
  obtain ⟨_,_,rest⟩ := unpack rest
  obtain ⟨⟨exit,t⟩,ran,rest⟩ := unpack rest
  cases exit with
  | normal v =>
    obtain ⟨_,_,hit⟩ := unpack rest
    have eq : v = .primitive expected := of_decide_eq_true (guarded hit)
    cases eq
    exact ⟨h,t,got,Iteration.Dispose.run_iff.mp ran⟩
  | _ => cases rest

def methodBody (done : Bool) (args : List V) (h : Memory) : Response :=
  match (argumentRecord root args).own Assign.lengthKey with
  | some (.data n ..) =>
    let u := setLocal h "argumentCount" true n
    let t := setLocal u "returnCalled" true (flag true)
    let (i,z) := t.allocate {prototype := some root, properties := [(key "done",.fresh (flag done))]}
    (.normal (.object i),z)
  | _ => stuck h

theorem effects (done : Bool) (args : List V) (h : Memory) :
    localValue (methodBody done args h).2 "argumentCount" = some (indexValue args.length) ∧
    localValue (methodBody done args h).2 "returnCalled" = some (flag true) := by
  unfold methodBody
  rw [argument_length]
  exact ⟨rfl,rfl⟩

def ops (fn : ObjectId) (done : Bool) : Hooks Cell :=
  ⟨(fun f _ args h => if f = fn then methodBody done args h else stuck h),
   fun _ f => f == fn⟩

theorem called_once {h i fn done} (hit : Get (ops fn done).call h i returnKey (.object i)
    h.nodes.length (.normal (.object fn),h)) :
    Iteration.Dispose.run (ops fn done) h i =
      some (.normal .undef,(methodBody done [] h).2) ∧
    localValue (methodBody done [] h).2 "argumentCount" = some (indexValue 0) ∧
    localValue (methodBody done [] h).2 "returnCalled" = some (flag true) := by
  have yes : (ops fn done).callable h fn = true := Nat.beq_refl fn
  refine ⟨?_,effects done [] h⟩
  have eq : (ops fn done).call fn (.object i) [] h = methodBody done [] h := by
    change (if fn = fn then _ else _) = _
    rw [ite_eq_left rfl]
  have ok : ∃ v, methodBody done [] h = (.normal v,(methodBody done [] h).2) := by
    unfold methodBody
    rw [argument_length]
    exact ⟨_,rfl⟩
  obtain ⟨v,body⟩ := ok
  exact Iteration.Dispose.discarded hit yes (eq.trans body)

def setup (c : Callback) (h : Memory) : Option (ObjectId × ObjectId × Memory) := do
  let (i,h) := h.allocate {prototype := some iterProto}
  let h := setLocal h "returnCalled" true (flag c.called)
  let h := setLocal h "argumentCount" true (.primitive (.number c.count))
  let (fn,t) := h.allocate IteratorShape.ordinaryFunction
  let (.normal true,z) ← set (IteratorStream.call ordinary) t i returnKey
    (.object fn) (.object i) t.nodes.length | none
  return (i,fn,z)

def issued (c : Callback) : Option Unit := do
  let h ← discover true
  let (i,fn,t) ← setup c h
  let _ ← findMethod true t i
  let (.normal _,z) ← Iteration.Dispose.run (ops fn c.done) t i | none
  guard (!(data z).invalid)
  guard (decide (localValue z "returnCalled" = some (flag c.expectCalled)))
  guard (decide (localValue z "argumentCount" = some (.primitive (.number c.expectCount))))

theorem issued_ok {c} (ok : issued c = some ()) :
    ∃ h i fn t v z, discover true = some h ∧ setup c h = some (i,fn,t) ∧
      Iteration.Dispose.Disposed (ops fn c.done) t i (.normal v,z) ∧
      localValue z "returnCalled" = some (flag c.expectCalled) ∧
      localValue z "argumentCount" = some (.primitive (.number c.expectCount)) := by
  obtain ⟨h,disc,rest⟩ := unpack ok
  obtain ⟨⟨i,fn,t⟩,made,rest⟩ := unpack rest
  obtain ⟨_,_,rest⟩ := unpack rest
  obtain ⟨⟨exit,z⟩,ran,rest⟩ := unpack rest
  cases exit with
  | normal v =>
    obtain ⟨_,_,rest⟩ := unpack rest
    obtain ⟨_,one,two⟩ := unpack rest
    exact ⟨h,i,fn,t,v,z,disc,made,Iteration.Dispose.run_iff.mp ran,
      of_decide_eq_true (guarded one),of_decide_eq_true (guarded two)⟩
  | _ => cases rest

end Disposal
end JsProof.Test262.IteratorProps
