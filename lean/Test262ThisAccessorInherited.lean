import Test262ThisAccessorCalls

/-!
ECMA-262 §§6.2.5.5 and 10.1.8.1. Numeric member access allocates a temporary wrapper to search the prototype chain. Get keeps the primitive as the receiver. If a second wrapper is needed at the call boundary it must be fresh and carry the original primitive.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThisAccessor
open GeneratorMeta (V key ascii num str flag unpack repack)
open ObjectBox (World Brand realm put initial)
open Objects (ObjectId Object Descriptor Key)
open Objects.ArrayCallback (BindsThis bindThis bindThis_iff)
open Values (Text)

theorem allowed {P : Prop} [Decidable P] {u : Unit}
    (ok : (guard P : Option Unit) = some u) : P := by
  rw [guard] at ok
  split at ok
  next yes => exact yes
  next => cases ok

structure Access where
  base : ObjectId
  lookupHeap : World
  received : V
  after : World

/-- The lookup object is temporary. Exactly the primitive base is passed
to the getter. A sloppy call boxes the original primitive again. -/
def retrieve (fn : ObjectId) (h : World) (strict : Bool) (v : V) : Option Access := do
  let (.normal i,t) ← boxing h v | none
  let some ⟨owner,.accessor (some actual) none false false⟩ ←
    Objects.search t i (key "x") 3 | none
  guard (owner = Brand.ordinary.prototype ∧ actual = fn)
  let (w,s) ← active strict t v
  pure ⟨i,t,w,s⟩

structure ReadNumber (fn : ObjectId) (h : World) (strict : Bool) (v : V) (a : Access) : Prop where
  toObject : boxing h v = some (.normal a.base,a.lookupHeap)
  inherited : Objects.Search a.lookupHeap a.base (key "x") 3
    (some ⟨Brand.ordinary.prototype,.accessor (some fn) none false false⟩)
  call : BindsThis boxing global a.lookupHeap strict v a.received a.after

theorem retrieve_iff : retrieve fn h strict v = some a ↔ ReadNumber fn h strict v a := by
  constructor
  · intro ok
    obtain ⟨⟨out,t⟩,convert,ok⟩ := unpack ok
    cases out with
    | normal i =>
      obtain ⟨found,hit,ok⟩ := unpack ok
      split at ok
      next owner actual =>
        obtain ⟨_,guarded,ok⟩ := unpack ok
        obtain ⟨⟨w,s⟩,bound,last⟩ := unpack ok
        obtain ⟨rfl,rfl⟩ := allowed guarded
        cases last
        exact ⟨convert,Objects.search_iff.mpr hit,bindThis_iff.mp bound⟩
      next => cases ok
    | _ => cases ok
  · rintro ⟨convert,hit,bound⟩
    exact repack convert (repack hit.run (repack (show (guard
      (Brand.ordinary.prototype = Brand.ordinary.prototype ∧ fn = fn) : Option Unit) =
        some () by rw [guard,ite_eq_left ⟨rfl,rfl⟩];rfl)
      (repack (bindThis_iff.mpr bound) rfl)))

theorem ReadNumber.get (ok : ReadNumber fn h strict v a) (fallback : Calls) :
    Objects.Get (handler fallback strict fn .read) a.lookupHeap a.base (key "x") v 3
      (.normal a.received,a.after) :=
  reads ok.inherited.run (bindThis_iff.mpr ok.call) fallback

theorem ReadNumber.strict_frame (ok : ReadNumber fn h true v a) :
    a.received = v ∧ a.after = a.lookupHeap := by
  have same := ok.call.unique .exactValue
  exact ⟨congrArg Prod.fst same,congrArg Prod.snd same⟩

theorem ReadNumber.second_box (ok : ReadNumber fn h false v a)
    (primitive : Objects.ArrayCallback.boxable v = true) :
    ∃ j o, a.received = .object j ∧ j ≠ a.base ∧
      h.node a.base = none ∧ a.lookupHeap.node a.base = some o ∧
      a.lookupHeap.node j = none ∧ a.after.node j = some o ∧
      a.after.extra = ObjectBox.remember a.lookupHeap.extra j v := by
  obtain ⟨i,b,wrap,id,fresh,seen,_⟩ := Objects.Assign.freshBox_effect ok.toObject
  change Objects.Completion.normal a.base = Objects.Completion.normal i at id
  cases Objects.Completion.normal.inj id
  obtain ⟨j,o,eq,other,empty,kept,memo⟩ := Objects.ArrayCallback.wrapper_fresh primitive ok.call
  cases Option.some.inj (wrap.symm.trans other)
  have distinct : j ≠ a.base := by
    intro eq
    rw [eq] at empty
    cases empty.symm.trans seen
  exact ⟨j,b,eq,distinct,fresh,seen,empty,kept,memo⟩

end JsProof.Test262.ThisAccessor
