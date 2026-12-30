import Test262CallerPolicyRead
import ObjectFunctionDispatch
import ObjectBoundForward
import Test262StrictCallerHook

/-!
Receiver and argument forwarding. Accessor allocation and dispatch use a disjoint projection of their two objects, as in StrictCaller. The error returned by those callbacks is derived separately from the leaf.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallerPolicy
open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Values (Text)
open GeneratorMeta (ascii key str num V)
open AsyncFromSync (take finish tight textToken numberToken)
open JsProof.Objects
def Arg.raw : Arg → V
  | .omitted | .undef => .primitive .undef
  | .nil => .primitive .null
  | .object => .object 10
  | .global | .top => .object 9
def Arg.bound (a : Arg) (strict : Bool) :=
  if strict then a.raw else
    match a with
    | .object => Value.object 10
    | _ => Value.object 9
theorem this_argument {S} (box : Assign.Boxing S) (h : Heap S)
    (a : Arg) (strict : Bool) :
    ArrayCallback.bindThis box 9 strict h a.raw = some (a.bound strict,h) := by
  cases strict <;> cases a <;> rfl
def forward {S} (op : Way) (call : FunctionDispatch.Invoke S)
    (h : Heap S) (f : ObjectId) (self : V) :=
  match op with
  | .bind => BoundForward.Binding.invoke ⟨f,self,[]⟩ call h (.primitive .undef) []
  | .apply => FunctionDispatch.run (fun _ _ => true) (fun _ _ => none) call h self
      (.apply (.primitive .undef)) (.object f)
  | .call => FunctionDispatch.run (fun _ _ => true) (fun _ _ => none) call h self
      (.call []) (.object f)
theorem transparent {S} (op : Way) (invoke : FunctionDispatch.Invoke S)
    (h : Heap S) (f : ObjectId) (self : V) :
    forward op invoke h f self = invoke h f self [] := by
  cases op <;> rfl
def Via.actual : Via → Arg
  | .dispatch _ a => a
  | _ => .omitted
def Via.enter {S} (v : Via) (call : FunctionDispatch.Invoke S)
    (h : Heap S) (f : ObjectId) :=
  match v with
  | .dispatch op a => forward op call h f a.raw
  | _ => call h f (.primitive .undef) []
theorem entered {S} (v : Via) (invoke : FunctionDispatch.Invoke S)
    (h : Heap S) (f : ObjectId) :
    v.enter invoke h f = invoke h f v.actual.raw [] := by
  cases v with
  | dispatch op a => exact transparent op ..
  | _ => rfl
def Routed (v : Via) (strict : Bool) : Prop :=
  (∀ {S} (call : FunctionDispatch.Invoke S) (h : Heap S) f,
    v.enter call h f = call h f v.actual.raw []) ∧
  (∀ {S} (box : Assign.Boxing S) (h : Heap S),
    ArrayCallback.bindThis box 9 strict h v.actual.raw = some (v.actual.bound strict,h))
theorem routing (v : Via) (strict : Bool) : Routed v strict :=
  ⟨fun call => entered v call,fun box h => this_argument box h ..⟩
def opOf : Option Nat → StrictCaller.Operation
  | none => .read
  | some n => .write n
def transfer : Form → Prop
  | .through v => Routed v true
  | .wrapper v => Routed v false
  | .accessor literal v => StrictCaller.Dispatch (key "foo") literal (opOf v)
  | .alternate .getter =>
    StrictCaller.Dispatch (key "gNonStrict") true .read ∧
    (StrictCaller.installed (key "gNonStrict") true .read).own (key "gNonStrict") =
      some (.accessor (some 1) none true true)
  | .alternate .bound => Routed (.dispatch .bind .nil) false
  | _ => True
theorem transferred (p : Form) : transfer p := by
  cases p with
  | through v => exact routing ..
  | wrapper v => exact routing ..
  | accessor literal v => exact StrictCaller.dispatched ..
  | alternate h =>
    cases h with
    | bound => exact routing ..
    | getter => exact ⟨StrictCaller.dispatched ..,Object.own_put ..⟩
    | _ => trivial
  | _ => trivial

end JsProof.Test262.CallerPolicy
