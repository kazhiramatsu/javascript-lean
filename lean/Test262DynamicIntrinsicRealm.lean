import Test262DynamicActiveRun
import ObjectRules

/-!
Preserve the original constructor binding across a writable global replacement. NewPromiseCapability uses the realm intrinsic. This fragment observes pure methods by identity and calls only the standard allocation path. The user function body has one throw statement whose string value is retained for the alternative constructor call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicIntrinsic
open DynamicActive (Batch capability submit)
open DynamicActive.Intrinsic (realm native noGetter key read)
open Values
open Objects (Object)

abbrev Heap := Objects.Heap Unit

-- The realm reserves 0..8 as in DynamicActive, including intrinsic
-- Promise at 4 and Promise.prototype at 1. The new native methods live
-- at 9 and 10. The helper supplies global 11. Ids 12..14 describe
-- the three built-in methods. Object 15 is the user function and 16
-- is the freshly allocated promise.
def prototype : Object :=
  {prototype := some 2,properties := [
    (key "then",.data (.object 3) true false true),
    (key "catch",.data (.object 9) true false true),
    (key "finally",.data (.object 10) true false true),
    (key "constructor",.data (.object 4) true false true),
    (.symbol 1,.data (.primitive (.text (DynamicActive.Intrinsic.ascii "Promise")))
      false false true)]}

def globalObject (ctor : Nat) : Object :=
  {prototype := some 2,properties := [(key "Promise",.data (.object ctor) true false true),
    (key "Object",.data (.object 8) true false true)]}

def builtin (id : Nat) := Objects.Descriptor.data (.object id) true false true

def objectPrototype : Object :=
  {properties := [(key "toString",builtin 5),(key "constructor",builtin 8),
    (key "hasOwnProperty",builtin 12)]}

def functionPrototype : Object :=
  {prototype := some 2,properties := [(key "call",builtin 13)]}

def objectConstructor : Object :=
  {prototype := some 7,properties := [
    (key "prototype",.data (.object 2) false false false),(key "getPrototypeOf",builtin 14)]}

def start : Heap :=
  let h := (realm.setNode 1 prototype).setNode 2 objectPrototype
  let h := (h.setNode 7 functionPrototype).setNode 8 objectConstructor
  ⟨h.nodes ++ [native,native,globalObject 4,native,native,native],()⟩

def swapped : Heap := (start.allocate native).2.setNode 11 (globalObject 15)

def saveAndWrite : Option (Nat × Heap) := do
  let (.normal (.object saved),h) ← read start 11 (key "Promise") | none
  let (replacement,h) := h.allocate native
  let (.normal true,t) ← Objects.set noGetter h 11 (key "Promise") (.object replacement)
    (.object 11) 1 | none
  return (saved,t)

structure Replaced : Prop where
  saved : Objects.Get noGetter start 11 (key "Promise") (.object 11) 4
    (.normal (.object 4),start)
  fresh : start.node 15 = none
  assigned : Objects.Set noGetter (start.allocate native).2 11 (key "Promise") (.object 15)
    (.object 11) 1 (.normal true,swapped)
  completed : saveAndWrite = some (4,swapped)
  changed : Objects.Get noGetter swapped 11 (key "Promise") (.object 11) 4
    (.normal (.object 15),swapped)

theorem replaced : Replaced :=
  ⟨Objects.get_iff.mpr rfl,rfl,Objects.set_iff.mpr rfl,rfl,Objects.get_iff.mpr rfl⟩

structure Program where
  original : String
  body : Text
  binding : String
  path : Text
  deriving Repr

def tail : DynamicSyntax.Tail := ⟨false,false⟩

def pending (p : Program) := (submit (.literal p.path) {}).2

def promiseObject : Object := {prototype := some 1}

def issued := (swapped.allocate promiseObject).2

-- Selecting the user constructor would run its unconditional throw
-- before allocating the capability. The intrinsic reads its newTarget's
-- prototype, allocates a fresh object and associates its task identity.
def construct (p : Program) (h : Heap) (ctor : Nat) :
    Option (Objects.Outcome Unit (Nat × Nat × Batch)) := do
  if ctor = 15 then return (.throwValue (.primitive (.text p.body)),h)
  guard (ctor = 4)
  let (.normal (.object proto),h') ← read h ctor (key "prototype") | none
  let (obj,t) := h'.allocate {prototype := some proto}
  let (id,b) ← capability (.literal p.path) tail {}
  return (.normal (obj,id,b),t)

def invokeGlobal (p : Program) := do
  let (.normal (.object ctor),h) ← read swapped 11 (key "Promise") | none
  construct p h ctor

def evaluate (p : Program) := do
  let (saved,h) ← saveAndWrite
  let (.normal (obj,id,b),t) ← construct p h 4 | none
  return (saved,obj,id,b,t)

theorem wrong_target (p : Program) :
    invokeGlobal p = some (.throwValue (.primitive (.text p.body)),swapped) := rfl

theorem intrinsic (p : Program) :
    evaluate p = some (4,16,0,pending p,issued) ∧
    (pending p).tasks.lookup 0 = some (.pending []) ∧
    swapped.node 16 = none ∧ issued.node 16 = some promiseObject ∧
    Objects.Get noGetter issued 11 (key "Promise") (.object 11) 4
      (.normal (.object 15),issued) :=
  ⟨rfl,rfl,rfl,rfl,Objects.get_iff.mpr rfl⟩

end JsProof.Test262.DynamicIntrinsic
