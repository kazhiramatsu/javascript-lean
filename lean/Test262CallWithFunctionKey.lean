import Test262CallWithRebind

/-!
The left operand of the in expression is a function, not its binding name. After string-hint ToPrimitive, the unmodified Function.prototype.toString result supplies the key. Its exact text may be host-dependent. Checking a superset of all permitted strings avoids choosing an implementation-specific rendering.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallWith
open Objects (Heap Object ObjectId Descriptor)
open GeneratorMeta (V flag key ascii num str fn unpack repack)
open WithCapture (Memory Store Record Chain Action data variableSlot ctx write load normal
  assign returning constant capture under close)
open WithEval (globalScope environment)
open BlockAbrupt (follow)
open FunctionResolution (string)
open Values (Text)

namespace FunctionKey

/-- Every source spelling of the function expression includes the
opening parenthesis of its formal list. The alternative NativeFunction
grammar has the same mandatory punctuator. -/
def spelling (before after : Text) : Text := before ++ (40 :: after)

def opens : Text → Bool
  | [] => false
  | x::xs => if x = 40 then true else opens xs

theorem paren (a b : Text) : opens (spelling a b) = true := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    change opens (x :: spelling xs b) = true
    rw [opens,ih]
    split <;> rfl

/-- String keys of the represented fresh holder and of its unmodified
Object prototype, including the optional web-legacy properties. -/
def keys : List Text :=
  ["a","constructor","hasOwnProperty","isPrototypeOf","propertyIsEnumerable","toLocaleString",
   "toString","valueOf","__proto__","__defineGetter__","__defineSetter__","__lookupGetter__",
   "__lookupSetter__"].map ascii

theorem clean : keys.all (fun k => !opens k) = true := by kernel_rfl

theorem disjoint {names : List Text} (ok : names.all (fun k => !opens k) = true)
    (a b : Text) : Objects.ForIn.recorded (spelling a b) names = false := by
  cases found : Objects.ForIn.recorded (spelling a b) names with
  | false => rfl
  | true =>
    have wrong : (!opens (spelling a b)) = true :=
      (Values.checked_all _ _).mp ok _ (Objects.ForIn.recorded_iff.mp found)
    rw [paren] at wrong
    cases wrong

def run (x y : V) (a b : Text) : Option (List V) := do
  let s ← normal (underGlobal Captured.captureA) (Captured.fresh x y)
  let holder ← s.heap.node 1
  let global ← s.heap.node 0
  let .object i ← read s.heap 0 "__func" | none
  let _ ← WithCapture.find i s.heap.extra.code
  let absent := (holder.own (key "__func")).isSome
  let defined := (global.own (key "__func")).isSome
  let includes := Objects.ForIn.recorded (spelling a b) keys
  let equal := decide (Objects.Value.object i = .undef)
  pure [flag absent,flag defined,flag includes,flag equal]

theorem universal (x y : V) (a b : Text) :
    run x y a b = some [flag false,flag true,flag false,flag false] := by
  change some [flag false,flag true,flag (Objects.ForIn.recorded (spelling a b) keys),flag false] = _
  rw [disjoint clean]

end FunctionKey

end JsProof.Test262.CallWith
