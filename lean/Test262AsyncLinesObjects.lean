import Test262AsyncFactoryObject

/-!
Reuse AsyncFactory for callability, nonconstructibility, the inherited async-function prototype, ordinary instanceof and an absent .prototype. No async body executes in this profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncLines
open JsProof.Values (Text)
open JsProof.Objects
open GeneratorMeta (V key flag str ascii)

open AsyncFactory (initial allocate base ctor)
open GeneratorMeta (World functionProto functionCtor poisonCall)

def fresh (name : String) := allocate (initial .plain) base name 0

def shape (name : String) : Prop :=
  let (i,h) := fresh name
  h.parent i = some (.object base) ∧ h.parent base = some (.object functionProto) ∧
  h.data i (key "name") = some (str name) ∧ h.data i (key "constructor") = some (.object ctor) ∧
  (h.role i).callable = true ∧ (h.role i).constructible = false ∧
  h.has i (key "prototype") = some false ∧
  Objects.Get poisonCall h.heap i (key "prototype") (.object i) 12 (.normal .undef,h.heap) ∧
  h.instanceTest (.object i) functionCtor = some true ∧
  GeneratorMeta.Chain h.heap functionProto i 12 true

theorem made (name : String) : shape name := by
  obtain ⟨p,n,_,c,a,b,q,d,e,f⟩ := AsyncFactory.instance_properties .plain name 0
  exact ⟨p,rfl,n,c,a,b,q,d,e,f⟩

-- A named expression keeps its name private. The read walks the object
-- chain, including AsyncFunction.prototype and Function.prototype.
def property : Option V := do
  let (i,h) := fresh "foo"
  let (.normal result,_) ← Objects.get poisonCall h.heap i (key "prototype") (.object i) 12 | none
  guard (h.read "foo").isNone
  pure result

def declare : Option World := do
  let (i,h) := fresh "foo"
  h.bind "foo" (.object i)

def instanceResult : Option Bool := do
  let h ← declare
  let v ← h.read "foo"
  h.instanceTest v functionCtor

theorem localName :
    shape "foo" ∧ (fresh "foo").2.read "foo" = none ∧ property = some .undef :=
  ⟨made "foo",rfl,rfl⟩

theorem globalName :
    shape "foo" ∧ ∃ h, declare = some h ∧
      h.read "foo" = some (.object (fresh "foo").1) ∧ instanceResult = some true :=
  ⟨made "foo",_,rfl,rfl,rfl⟩

-- The pinned helper obtains its result from the inherited constructor of
-- a separate unnamed async function. The checked arrow is created later.
def helper : Option World := do
  let (i,t) := fresh ""
  let ref ← t.data i (key "constructor")
  t.bind "AsyncFunction" ref

def arrowResult : Option (V × V) := do
  let h ← helper
  let (i,t) := allocate h base "" 0
  let actual ← t.parent i
  let .object c ← t.read "AsyncFunction" | none
  let expected ← t.data c (key "prototype")
  pure (actual,expected)

theorem arrow :
    shape "" ∧ (∃ h, helper = some h ∧ h.read "AsyncFunction" = some (.object ctor) ∧
      (allocate h base "" 0).1 ≠ (fresh "").1) ∧
    arrowResult = some (.object base,.object base) :=
  ⟨made "",⟨_,rfl,rfl,by decide⟩,rfl⟩

end JsProof.Test262.AsyncLines
