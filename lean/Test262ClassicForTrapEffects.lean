import Test262ClassicForProgress
import Test262ForOfSyntax

/-!
Closed throwing IIFEs have no local reads beyond their literal
arguments. Separate an exception payload from the surviving global
store. A first abrupt position prevents all later reads and writes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForTrap
open ClassicFor (Action Begin Countdown Execution Final Loop Tick Trace always skip)
open ForOf (Exit Scalar)
open JsProof.Values (Text)
open GeneratorMeta (ascii)

structure Slots where
  left : Option Text := none
  right : Option Text := none
  reached : Option Text := none
  counter : Nat := 0
  deriving DecidableEq, Lean.ToExpr

/-- The private exception slot stores the payload of a thrown primitive.
The shared exit tag .raised .ordinary signals an occupied slot. The
catch boundary projects the global bindings separately. -/
structure Frame where
  store : Slots := {}
  payload : Option Scalar := none
  deriving DecidableEq

def fail (x : Scalar) (s : Frame) : Frame := {s with payload := some x}

def raised {α : Type} (x : Scalar) : Action Frame α :=
  fun s => (.error .ordinary,fail x s)

def throwing (x : Text) (s : Frame) : Exit × Frame :=
  (.raised .ordinary,fail (.text x) s)

def flags (a b : Text) (s : Frame) : Frame :=
  {s with store := {s.store with left := some a,right := some b}}

def setBody (v : Text) (s : Frame) : Frame :=
  {s with store := {s.store with reached := some v}}

inductive Setup where
  | absent
  | trap (reason : Text)
  | pair (a b : Text)
  deriving Lean.ToExpr

inductive Work where
  | trap (reason : Text)
  | declare (value : Text)
  | assign (value : Text)
  deriving Lean.ToExpr

def Setup.run : Setup → Action Frame Unit
  | .absent => skip
  | .trap text => raised (.text text)
  | .pair a b => fun s => (.ok (),flags a b s)

def Work.run : Work → Frame → Exit × Frame
  | .trap text => throwing text
  | .declare v => fun s => (.normal none,setBody v s)
  | .assign v => fun s => (.normal (some (.text v)),setBody v s)

def tested : Option Text → Action Frame Objects.Value
  | none => always
  | some text => raised (.text text)

def changed : Option Text → Action Frame Unit
  | none => skip
  | some text => raised (.text text)

def machine (init : Setup) (test : Option Text) (body : Work) (inc : Option Text) :
    Loop Frame := ⟨init.run,skip,tested test,body.run,changed inc⟩

def failed (phase : ClassicFor.Phase) (reason : Scalar) (state : Frame) : Final Frame :=
  ⟨phase,.raised .ordinary,fail reason state⟩

theorem first (x test body inc s) :
    Execution (machine (.trap x) test body inc) [] 0 s (failed .init (.text x) s) :=
  ⟨_,.initFail rfl,.done⟩

theorem second (a b x body inc s) :
    Execution (machine (.pair a b) (some x) body inc) [] 1 s
      (failed .test (.text x) (flags a b s)) :=
  ⟨_,.ready rfl rfl,.next (.abrupt rfl) .done⟩

theorem third (x inc s) :
    Execution (machine .absent none (.trap x) inc) [] 1 s (failed .body (.text x) s) :=
  ⟨_,.ready rfl rfl,.next (.stop rfl rfl rfl rfl) .done⟩

theorem fourth (v x s) :
    Execution (machine .absent none (.declare v) (some x)) [] 1 s
      (failed .increment (.text x) (setBody v s)) :=
  ⟨_,.ready rfl rfl,.next (.change rfl rfl rfl rfl rfl rfl) .done⟩

end JsProof.Test262.ClassicForTrap
