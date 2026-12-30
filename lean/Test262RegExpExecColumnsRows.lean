import Test262RegExpExecColumnsRun

/-! A call group and the standalone checks belong to the same Script.
They share all earlier heap allocations, including their match arrays. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.RegExpExecColumns
open Objects
open StringScripts (World)
open Values (Text Datum)
open RegExpBorrowedText (Header Literal Call)
open RegExpExecSlice (LocalResult bound)
open RegExpGroupView (checkArray ComparedTo compared)

structure Observation where
  literal : Literal
  expected : Text
  deriving Lean.ToExpr

def single (s : Text) (h : World) (p : Observation) : Option World := do
  let (_,i,w) ← direct false p.literal s h
  checkArray w i [.text p.expected]

def Single (s : Text) (h : World) (p : Observation) (t : World) :=
  ∃ rx i w, Direct false p.literal s h rx i w ∧ ComparedTo w i [.text p.expected] t

theorem observed (ok : single s h p = some t) : Single s h p t := by
  obtain ⟨⟨rx,i,w⟩,hit,last⟩ := Assign.bind_some_iff.mp ok
  exact ⟨rx,i,w,called hit,compared last⟩

inductive Line where
  | invoke (row : RegExpExecSlice.Row)
  | fields (d : Captures)
  | constant (name : String) (s : Text) (first second : Observation)
  deriving Lean.ToExpr

abbrev Program := RegExpBorrowedText.Script Line

def step (f : Header) (h : World) : Line → Option World
  | .invoke row => RegExpExecSlice.step f h row
  | .fields d => captures f h d
  | .constant _ s p q => do
    guard (Strings.allowed s)
    let u ← single s h p
    single s u q

inductive Step (f : Header) (h : World) : Line → World → Prop where
  | invoke : RegExpExecSlice.Step f h row t → Step f h (.invoke row) t
  | fields : Captured f h d t → Step f h (.fields d) t
  | constant : Text.Representable s → LocalResult name (.primitive (.text s)) →
      Single s h p u → Single s u q t → Step f h (.constant name s p q) t

theorem stepped (ok : step f h line = some t) : Step f h line t := by
  cases line with
  | invoke => exact .invoke (RegExpExecSlice.stepped ok)
  | fields => exact .fields (captured ok)
  | constant =>
    obtain ⟨_,valid,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨u,first,last⟩ := Assign.bind_some_iff.mp rest
    exact .constant (Strings.allowed_iff.mp (GeneratorMeta.guarded valid)) (bound _ _)
      (observed first) (observed last)

def check := RegExpBorrowedText.check step
def Verified := RegExpBorrowedText.Verified Step

theorem verified (ok : check p = true) : Verified p := RegExpBorrowedText.verified stepped ok

end JsProof.Test262.RegExpExecColumns
