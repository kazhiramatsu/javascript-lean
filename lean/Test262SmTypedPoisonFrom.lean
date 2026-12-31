import Test262SmTypedPoisonRead

/-!
ECMA-262 2025 §§23.2.2.1 and 23.2.3.35. Trace the mandatory GetMethod(source, %Symbol.iterator%) followed by GetIteratorFromMethod. The receiver is the original detached view. TypedArrayCreateFromConstructor is unreachable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedPoison
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)
open TypedArrayStates (Layout callbackId)
open TypedArrayBrands (Entry)
open TryCatch (World)


def methodFrom : Entry := ⟨0,.constructor,"from",1,.from⟩
def methodValues : Entry := ⟨32,.prototype,"values",0,.validate⟩

-- The unmodified inherited factory is called with the concrete constructor.
-- The source is still an object after detachment, so the method at
-- @@iterator is retrieved. Its call fails before iterator allocation.
def Factory :=
  let k := TypedArrayProperties.propertyKey (.named "from")
  let h := projection .int32 .constructor (.named "from")
  let i := address .constructor .int32
  ∀ cb : Calls Unit, Get cb h i k (.object i) 2 (.normal (.object methodFrom.id),h)

def Iterator (l : Layout) :=
  let h := projection l.kind .prototype .iterator
  let k := TypedArrayProperties.propertyKey .iterator
  ∀ cb : Calls Unit, Get cb h (address .prototype l.kind) k target 2
    (.normal (.object methodValues.id),h)

theorem factory : Factory :=
  TypedArrayFamily.method_read (key:=.named "from") (s:=.constructor) rfl rfl .int32

theorem iterator (l : Layout) : Iterator l := by
  intro cb
  exact ⟨_,TypedArrayFamily.inherited (key:=.iterator) (s:=.prototype) rfl
    (descriptor:=.data (.object methodValues.id) true false true) rfl l.kind,.data⟩

structure Stopped (l : Layout) : Prop where
  readMethod : Factory
  resolve : TypedArrayBrands.resolve .constructor "from" = some methodFrom
  callable : (l.store .detached).callable (.object methodFrom.id) = true
  constructorOK : (TypedArrayBrands.Node.concrete .int32).constructible = true
  symbolMethod : Iterator l
  iterable : (l.store .detached).callable (.object methodValues.id) = true
  aliases : TypedArrayBrands.resolve .prototype "values" = some methodValues
  invoke : TypedArrayBrands.call (l.store .detached) (.object methodValues.id) target [] =
    some (.fail .bounds)

theorem stopped (l : Layout) : Stopped l := by
  have resolved : TypedArrayBrands.resolve .prototype "values" = some methodValues := rfl
  exact ⟨factory,rfl,rfl,rfl,iterator l,rfl,resolved,
    (TypedArrayStates.invoke_route resolved (l.store .detached) []).trans
      (TypedArrayStates.validate_first (TypedArrayStates.detached l))⟩

structure From (n : Nat) : Prop where
  bounded : n ≤ 4096
  ready : SmTypedHook.Begun n
  getter : SmTypedHook.captured n
  change : TypedArraySetup.Detached (SmTypedHook.layout n) (SmTypedHook.bytesOf n)
  failed : Stopped (SmTypedHook.layout n)
  error : Checked .typeError HarnessSelf.initial (next .typeError HarnessSelf.initial)

theorem from_iff {n} : n ≤ 4096 ↔ From n := by
  constructor
  · intro ok
    exact ⟨ok,SmTypedHook.begun ok,SmTypedHook.buffer n,TypedArraySetup.detach _ _,
      stopped _,SmIntrinsicError.initial.checked _⟩
  · exact From.bounded

end JsProof.Test262.SmTypedPoison
