import Test262AsyncGeneratorGetterObject

/-!
Installation uses ToPropertyDescriptor and OrdinaryDefineOwnProperty without invoking the supplied getter. The later ordinary Get correctly shadows the inherited constructor. Its abrupt completion carries a new Error, and the subsequent message lookup observes exactly its own string data property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorGetter
open Values

variable (msg : Text)

theorem inherited : Objects.Get (getter msg) initial 0 constructorKey (.object 0) 2
    (.normal (.object 2),initial) := Objects.get_iff.mpr rfl

theorem defined : define msg = some (.normal (.object 0),installed) := rfl

theorem descriptor :
    Objects.Properties.Applied native constructorKey {getter := some (some 3)} shadow :=
  Objects.Properties.define_iff.mp rfl

theorem configured : configure msg = some installed := rfl

theorem no_effect : installed.extra = [] ∧ installed.node 1 = initial.node 1 ∧
    installed.node 0 = some shadow ∧
    shadow.own constructorKey = some (.accessor (some 3) none false false) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem thrown : Objects.Get (getter msg) installed 0 constructorKey (.object 0) 2
    (.throwValue (.object 5),invoked msg) := Objects.get_iff.mpr rfl

theorem raised : abrupt msg installed = some (5,invoked msg) := rfl

theorem message_read : Objects.Get (getter msg) (invoked msg) 5 messageKey (.object 5) 1
    (.normal (.primitive (.text msg)),invoked msg) := Objects.get_iff.mpr rfl

theorem message_checked : inspect msg (invoked msg) 5 = some (msg,invoked msg) := rfl

theorem only_call {id : Nat} {s : Store} (h : abrupt msg installed = some (id,s)) :
    id = 5 ∧ s = invoked msg ∧ s.extra = [⟨3,.object 0,[]⟩] ∧
      s.node 5 = some (exception msg) := by
  rw [raised] at h
  cases h
  exact ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.AsyncGeneratorGetter
