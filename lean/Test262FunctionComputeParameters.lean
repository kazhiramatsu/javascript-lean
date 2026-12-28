import Test262FunctionComputeOperands

/-!
Right-nested compound assignments read both left values before either write. The result records the inner and outer updates and the read-only view of supplied values. The separate callback fragment checks the installed identity before invoking the increment function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionCompute
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)
open Values (Number Text)
open FunctionReturn (Frame Env enter)
open FunctionResolution (string)
open Compound.ArithmeticNumber (sum product)

namespace Parameters

def prefixCall (strict : Bool) (arg : V) : Option Frame := do
  let frame := enter strict ["arg"] [arg]
  let inc ← LexicalInit.plusOne (← frame.get "arg")
  pure (frame.assign "arg" inc)

def readBack (name : String) (run : Option Frame) : Option V := do
  (← run).get name

theorem increment (strict : Bool) (v : V) :
    readBack "arg" (prefixCall strict v) = LexicalInit.plusOne v := by
  change ((LexicalInit.plusOne v).bind (fun w =>
    some ((enter strict ["arg"] [v]).assign "arg" w))).bind (fun f => f.get "arg") = _
  cases LexicalInit.plusOne v <;> rfl

def nested (strict : Bool) (x y z : V) : Option Frame := do
  let active := enter strict ["arg1","arg2","arg3"] [x,y,z]
  let left ← active.get "arg1"
  let right ← active.get "arg2"
  let interior ← ObjectBox.plus right (← active.get "arg3")
  let written := active.assign "arg2" interior
  let exterior ← ObjectBox.plus left interior
  pure (written.assign "arg1" exterior)

def plus (x y z : V) : Option V := do
  let w ← ObjectBox.plus y z
  ObjectBox.plus x w

theorem nested_value (strict x y z) :
    readBack "arg1" (nested strict x y z) = plus x y z := by
  change ((ObjectBox.plus y z).bind (fun w => (ObjectBox.plus x w).bind
    (fun v => some (((enter strict ["arg1","arg2","arg3"] [x,y,z]).assign
      "arg2" w).assign "arg1" v)))).bind (fun f => f.get "arg1") = _
  cases inner : ObjectBox.plus y z with
  | none => unfold plus; rw [inner]; rfl
  | some w =>
    unfold plus
    rw [inner]
    change ((ObjectBox.plus x w).bind (fun v => some (((enter strict
      ["arg1","arg2","arg3"] [x,y,z]).assign "arg2" w).assign "arg1" v))).bind
      (fun f => f.get "arg1") = ObjectBox.plus x w
    cases ObjectBox.plus x w <;> rfl

theorem both_written {x y z a b : V} (inner : ObjectBox.plus y z = some a)
    (outer : ObjectBox.plus x a = some b) (strict : Bool) :
    ∃ f, nested strict x y z = some f ∧ f.get "arg1" = some b ∧ f.get "arg2" = some a ∧
      f.get "arg3" = some z ∧ f.argument 0 = (if strict then x else b) ∧
      f.argument 1 = (if strict then y else a) ∧ f.actual = [x,y,z] := by
  let frame := enter strict ["arg1","arg2","arg3"] [x,y,z]
  refine ⟨(frame.assign "arg2" a).assign "arg1" b,?_,rfl,rfl,rfl,?_,?_,rfl⟩
  · exact repack (show frame.get "arg1" = some x from rfl)
      (repack (show frame.get "arg2" = some y from rfl)
        (repack (show frame.get "arg3" = some z from rfl)
          (repack inner (repack outer rfl))))
  · cases strict <;> rfl
  · cases strict <;> rfl

/-- The ordinary multiplier first resolves its parameter, calls the actual
function on its second parameter, then reads the third. The callback
parameter named arg belongs to its own frame. -/
def dispatch (strict : Bool) (f : V) (x : V) : Option V := do
  guard (f = .object 5)
  let active := enter strict ["arg"] [x]
  LexicalInit.plusOne (← active.get "arg")

def multiply (strict : Bool) (f x m : V) : Option V := do
  let active := enter strict ["incrementator","arg","mult"] [f,x,m]
  let inc ← active.get "incrementator"
  let y ← dispatch strict inc (← active.get "arg")
  ObjectBox.times y (← active.get "mult")

def value (x m : V) : Option V := do ObjectBox.times (← LexicalInit.plusOne x) m

theorem selected (strict x m) : multiply strict (.object 5) x m = value x m := by
  change (LexicalInit.plusOne x).bind (fun y => ObjectBox.times y m) = _
  rfl

theorem declined {id : ObjectId} (notInc : id ≠ 5) (strict x m) :
    multiply strict (.object id) x m = none := by
  have miss : (Objects.Value.object id) ≠ .object 5 := fun h => notInc (Objects.Value.object.inj h)
  have first : dispatch strict (.object id) x = none := by
    unfold dispatch guard
    rw [ite_eq_right miss]
    rfl
  change (dispatch strict (.object id) x).bind (fun y => ObjectBox.times y m) = none
  rw [first]
  rfl

end Parameters

end JsProof.Test262.FunctionCompute
