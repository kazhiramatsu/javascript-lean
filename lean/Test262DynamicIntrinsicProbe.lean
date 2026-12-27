import Test262DynamicIntrinsicRealm

/-!
Run the eight assertions in source order. Object.getPrototypeOf and Object.prototype.hasOwnProperty.call use their original function identities in the projected heap. All method lookups are reads of data descriptors on ordinary objects. Own-property inspection reads the receiver directly.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicIntrinsic
open DynamicActive.Intrinsic (read key noGetter)
open Values

inductive Method where
  | thenFn | catchFn | finallyFn
  deriving Repr, DecidableEq

def Method.field : Method → String
  | .thenFn => "then"
  | .catchFn => "catch"
  | .finallyFn => "finally"

def Method.identity : Method → Nat
  | .thenFn => 3
  | .catchFn => 9
  | .finallyFn => 10

def objectRead (h : Heap) (id : Nat) (name : String) : Option Nat := do
  let (.normal (.object v),_) ← read h id (key name) | none
  return v

def getPrototype (h : Heap) (promise : Nat) : Option Nat := do
  let obj ← objectRead h 11 "Object"
  let 14 ← objectRead h obj "getPrototypeOf" | none
  (← h.node promise).prototype

def hasOwn (h : Heap) (promise : Nat) (m : Method) : Option Bool := do
  let obj ← objectRead h 11 "Object"
  let proto ← objectRead h obj "prototype"
  let 12 ← objectRead h proto "hasOwnProperty" | none
  let 13 ← objectRead h 12 "call" | none
  return ((← h.node promise).own (key m.field)).isSome

-- In the closed realm the only observable equalities are object
-- identity and the comparison of a Boolean with false.
def compareMethod (h : Heap) (saved promise : Nat) (m : Method) : Option Bool := do
  let found ← objectRead h promise m.field
  let proto ← objectRead h saved "prototype"
  let expected ← objectRead h proto m.field
  return decide (found = expected)

def assertions (h : Heap) (saved promise : Nat) : Option (List Bool) := do
  let ctor ← objectRead h promise "constructor"
  let actual ← getPrototype h promise
  let expected ← objectRead h saved "prototype"
  let t ← compareMethod h saved promise .thenFn
  let c ← compareMethod h saved promise .catchFn
  let f ← compareMethod h saved promise .finallyFn
  let a ← hasOwn h promise .thenFn
  let b ← hasOwn h promise .catchFn
  let d ← hasOwn h promise .finallyFn
  return [decide (ctor = saved),decide (actual = expected),t,c,f,!a,!b,!d]

def script (p : Program) : Option (Datum × DynamicActive.Batch × Heap) := do
  let (saved,obj,_,b,h) ← evaluate p
  let [true,true,true,true,true,true,true,true] ← assertions h saved obj | none
  return (.undef,b,h)

structure Inherited (m : Method) : Prop where
  readPromise : Objects.Get noGetter issued 16 (key m.field) (.object 16) 4
    (.normal (.object m.identity),issued)
  readProto : Objects.Get noGetter issued 1 (key m.field) (.object 1) 4
    (.normal (.object m.identity),issued)
  missing : promiseObject.own (key m.field) = none
  identical : compareMethod issued 4 16 m = some true
  absent : hasOwn issued 16 m = some false

theorem inherited (m : Method) : Inherited m := by
  cases m <;> exact ⟨Objects.get_iff.mpr rfl,Objects.get_iff.mpr rfl,rfl,rfl,rfl⟩

structure Observed : Prop where
  ctor : Objects.Get noGetter issued 16 (key "constructor") (.object 16) 4
    (.normal (.object 4),issued)
  prototype : Objects.Get noGetter issued 4 (key "prototype") (.object 4) 4
    (.normal (.object 1),issued)
  direct : getPrototype issued 16 = some 1
  methods : ∀ m, Inherited m
  success : assertions issued 4 16 = some [true,true,true,true,true,true,true,true]

theorem observed : Observed :=
  ⟨Objects.get_iff.mpr rfl,Objects.get_iff.mpr rfl,rfl,inherited,rfl⟩

theorem succeeds (p : Program) : script p = some (.undef,pending p,issued) := by
  unfold script
  refine Objects.Assign.bind_some_iff.mpr ⟨_,(intrinsic p).1,?_⟩
  exact Objects.Assign.bind_some_iff.mpr ⟨_,observed.success,rfl⟩

end JsProof.Test262.DynamicIntrinsic
