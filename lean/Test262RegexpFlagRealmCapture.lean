import Test262RegexpFlagRealmWorld

/-! Both descriptor queries are issued from the primary realm. Each
returns a newly materialized getter field, irrespective of whether
the queried prototype belongs to that realm. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.RegexpFlagRealm
open Objects
open PrimitiveHome (key)
open IntrinsicOwn (Reads)

structure Captured (p : Pair) (r : Side) (h t : Heap Unit) : Prop where
  global : Reads h (address r .global) (key "RegExp") (.object (address r .regexp))
  proto : Reads h (address r .regexp) (key "prototype") (.object (address r .proto))
  snapshot : ∃ j, IntrinsicOwn.getOwnDescriptor h (address r .proto) (address .here .base)
      (p.atSide r).key = some (.normal (.object j),t) ∧
    IntrinsicOwn.Fresh h t (address .here .base) j (target r) ∧
    Reads t j IntrinsicOwn.Part.getter.key (.object (address r .getter))
  retained : Standard p t

theorem capture (std : Standard p h) (r : Side) : ∃ t, Captured p r h t := by
  have own : (contents p r .proto).own (p.atSide r).key = some (target r) := by
    cases shape : p.atSide r <;> rw [contents,shape] <;> rfl
  obtain ⟨i,t,ran,new⟩ := IntrinsicOwn.returned (std r .proto) own (address .here .base)
  exact ⟨t,(lookup std r).1,(lookup std r).2.1,⟨i,ran,new,new.read (f:=.getter) rfl⟩,
    fun u k => new.preserves (std u k)⟩

def Ready (p : Pair) (h : Heap Unit) :=
  (∀ k l, address .here k ≠ address .there l) ∧
  ∃ t, Captured p .here (initial p) t ∧ Captured p .there t h

theorem ready (p : Pair) : ∃ h, Ready p h ∧ Standard p h := by
  obtain ⟨t,a⟩ := capture (standard p) .here
  obtain ⟨h,b⟩ := capture a.retained .there
  exact ⟨h,⟨distinct,t,a,b⟩,b.retained⟩

end JsProof.Test262.RegexpFlagRealm
