import Test262OperatorClockWorld
import Test262Reflexivity

/-!
The runtime adds the evaluated operands left to right using ApplyStringOrNumericBinaryOperator. Distinct parameters expose the boundary if the host's rendering of epoch zero changes between the implicit and explicit additions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OperatorClock
set_option maxHeartbeats 1800000
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open GeneratorMeta (V key str flag num ascii)
open BinaryScript (Call State World record)

inductive Atom where
  | zero
  | truth (b : Bool)
  | ordinary
  deriving Repr, Lean.ToExpr

inductive Row where
  | twice
  | suffix (a : Atom) (expected : Text)
  deriving Repr, Lean.ToExpr

abbrev Program := List Row

def text (s : Text) : V := .primitive (.text s)

def Atom.units : Atom → Text
  | .zero => ascii "0"
  | .truth b => if b then ascii "true" else ascii "false"
  | .ordinary => ascii "[object Object]"

def Row.units : Row → Text → Text
  | .twice,s => s
  | .suffix a _,_ => a.units

def Row.want : Row → Text → Text
  | .twice,s => s
  | .suffix _ t,_ => t

def newObject (h : World) : Option (V × World) := do
  let (.ok v,t) ← BinaryScript.invoke true .object none h | none
  pure (v,t)

def right (h : World) : Row → Option (V × World)
  | .twice => do pure (← BinaryScript.lookup h "date",h)
  | .suffix .zero _ => some (num 0,h)
  | .suffix (.truth b) _ => some (flag b,h)
  | .suffix .ordinary _ => newObject h

def operands (h : World) (r : Row) : Option (V × V × World) := do
  let first ← BinaryScript.lookup h "date"
  let (second,t) ← right h r
  pure (first,second,t)

-- Both operands are evaluated before either is converted.
def implicitSum (s : Text) (h : World) (r : Row) : BinaryScript.Run := do
  let (first,second,t) ← operands h r
  Objects.Compound.calculate (arithmetic s) .add t first second

def toStringCall (s : Text) (h : World) : BinaryScript.Run := do
  let self@(.object i) ← BinaryScript.lookup h "date" | none
  let (.normal method,t) ← (operations s).get h i Conversion.toStringKey | none
  guard ((operations s).callable t method)
  (operations s).call t method self []

def explicitSum (s : Text) (h : World) (r : Row) : BinaryScript.Run := do
  let (.normal x,t) ← toStringCall s h | none
  let (.normal y,u) ← (match r with
    | .twice => toStringCall s t
    | .suffix _ suffix => some (.normal (text suffix),t)) | none
  Objects.Compound.calculate (arithmetic s) .add u x y

def run (s t : Text) (r : Row) : Option (V × V × World) := do
  let (.normal first,h) ← implicitSum s ready r | none
  let (.normal second,u) ← explicitSum t h r | none
  pure (first,second,u)

def plainId := ready.nodes.length
def plainTag (id : ObjectId) : Call := ⟨id,.object plainId,[]⟩
def spell := called showId []
def request := called exoticId [hint]

-- Newest call first, matching the shared BinaryScript log.
def Row.history : Row → List Call
  | .twice => [spell,spell,spell,request,spell,request]
  | .suffix .ordinary _ => [spell,plainTag BinaryScript.stringId,
      plainTag ObjectBox.Brand.ordinary.method,spell,request]
  | .suffix _ _ => [spell,spell,request]

def Row.endHeap (r : Row) := do
  let (_,_,w) ← operands ready r
  pure ({w with extra := {w.extra with calls := r.history}} : World)

theorem zeroText : ObjectBox.text (num 0) = some (ascii "0") := by kernel_rfl

theorem zeroConcat (s : Text) :
    Test262.Compound.concatenate (text s) (num 0) = some (.normal (text (s ++ ascii "0"))) := by
  rw [Test262.Compound.concatenate,zeroText]
  · rfl
  · intro _ impossible; cases impossible

theorem zeroCompute (s : Text) :
    Test262.Compound.compute .add (text s) (num 0) = some (.normal (text (s ++ ascii "0"))) := by
  unfold text
  rw [Test262.Compound.compute,ite_eq_left rfl]
  exact zeroConcat s

theorem zeroSum (s expected : Text) :
    implicitSum s ready (.suffix .zero expected) =
      some (.normal (text (s ++ ascii "0")),converted ready) := by
  have cal : Objects.Compound.Calculated (arithmetic s) .add ready date (num 0)
      (.normal (text (s ++ ascii "0")),converted ready) :=
    (.done (default_order s).2 (Objects.Compound.convert_iff.mp
      (show Objects.Compound.convert (arithmetic s) .add (converted ready) (num 0) =
        some (.normal (num 0),converted ready) from rfl))
      (zeroCompute s))
  have got : operands ready (.suffix .zero expected) = some (date,num 0,ready) := rfl
  rw [implicitSum,got]
  dsimp only [Bind.bind,Option.bind]
  exact Objects.Compound.calculate_iff.mpr cal

theorem projected (s t : Text) (r : Row) :
    run s t r = r.endHeap.map fun w =>
      (text (s ++ r.units s),text (t ++ r.want t),w) := by
  cases r with
  | twice => rfl
  | suffix a expected =>
    cases a with
    | truth b => cases b <;> rfl
    | zero => rw [run,zeroSum]; rfl
    | ordinary => rfl

end JsProof.Test262.OperatorClock
