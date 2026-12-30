import Test262StringReplacePlainReceiver
import Test262StringCallbackRealm
import ObjectStringPlus

/-! Formal parameters are selected by their declared positions.
The source grammar only permits string addition on the three
callback arguments supplied for a primitive search. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringReplacePlain
open Objects
open Values (Text Datum)
open StringScripts (World State operations)
open Strings.Plus (add Adds add_iff)

inductive Body where
  | offset (suffix : Text)
  | joined
  deriving Lean.ToExpr

def text (s : Text) := Objects.Value.primitive (.text s)
def number (n : Values.Number) := Objects.Value.primitive (.number n)

def Body.eval (b : Body) (h : World) (m : Text) (n : Values.Number) (s : Text) :
    Option (Text × World) :=
  match b with
  | .offset suffix => do
    let (.normal digits,t) ← Strings.toText operations h (number n) | none
    add operations t digits (text suffix)
  | .joined => do
    let (left,t) ← add operations h m (number n)
    add operations t left (text s)

inductive Evaluated (h : World) (m : Text) (n : Values.Number) (s : Text) :
    Body → Text → World → Prop where
  | offset : StringPattern.Converted h (number n) digits t →
      Adds operations t digits (text suffix) v u → Evaluated h m n s (.offset suffix) v u
  | joined : Adds operations h m (number n) left t →
      Adds operations t left (text s) v u → Evaluated h m n s .joined v u

theorem evaluated {b : Body} (ok : b.eval h m n s = some (v,u)) : Evaluated h m n s b v u := by
  cases b with
  | offset =>
    obtain ⟨⟨c,t⟩,cast,last⟩ := Assign.bind_some_iff.mp ok
    cases c with
    | normal => exact .offset (Strings.coerce_iff.mp cast) (add_iff.mp last)
    | _ => cases last
  | joined =>
    obtain ⟨⟨_,_⟩,left,last⟩ := Assign.bind_some_iff.mp ok
    exact .joined (add_iff.mp left) (add_iff.mp last)

def Body.callback (b : Body) : StringCallback.Callback := fun h args =>
  match args with
  | [.primitive (.text m),.primitive (.number n),.primitive (.text s)] => do
    let (v,t) ← b.eval h m n s
    return (.normal (text v),t)
  | _ => none

def Applied (b : Body) (h : World) (args : List Objects.Value)
    (out : Outcome State Objects.Value) :=
  ∃ m n s v t, args = [text m,number n,text s] ∧
    Evaluated h m n s b v t ∧ out = (.normal (text v),t)

theorem applied {b : Body} (ok : b.callback h args = some out) : Applied b h args out := by
  unfold Body.callback at ok
  split at ok
  next =>
    obtain ⟨⟨v,t⟩,run,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact ⟨_,_,_,v,t,rfl,evaluated run,rfl⟩
  next => cases ok

theorem entered (b : Body) (fn : ObjectId) (h : World) (args : List Objects.Value)
    (ok : (StringCallback.ops fn b.callback).strings.conversion.call h
      (.object fn) .undef args = some out) : Applied b h args out := by
  rw [StringCallback.invoke] at ok
  exact applied ok

theorem parameters (fn : ObjectId) (m s : Text) (k : Nat) :
    Strings.Functional.Job.args ⟨.object fn,s,m⟩ k =
      [text m,number (.ofNat k),text s] := rfl

end JsProof.Test262.StringReplacePlain
