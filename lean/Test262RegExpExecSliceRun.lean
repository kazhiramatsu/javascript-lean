import Test262RegExpExecSliceExtract

/-! The expected array is allocated only after the local function
returns. Its entries do not participate in matching or in the choice
of Unicode alphabet. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.RegExpExecSlice
open Objects
open StringScripts (World)
open Values (Text Datum)
open RegExpBorrowedText (Header Literal Call)
open RegExpSteps (ops)
open RegExpGroupView (checkArray ComparedTo compared)
open RegExpCore (AnswerId)
open RegExpUnit (external)

inductive Expected where
  | null
  | pair (s : Text) (index : Nat)
  deriving Lean.ToExpr

structure Row where
  localName : String
  literal : Literal
  expected : Expected
  deriving Lean.ToExpr

abbrev Program := RegExpBorrowedText.Script Row

def observe (h : World) : AnswerId → Expected → Option World
  | none,.null => some h
  | some i,.pair s n => checkArray h i [.text s,.number (.ofNat n)]
  | _,_ => none

inductive Observed (h : World) : AnswerId → Expected → World → Prop where
  | null : Observed h none .null h
  | pair : ComparedTo h i [.text s,.number (.ofNat n)] t →
      Observed h (some i) (.pair s n) t

theorem observed (ok : observe h a e = some t) : Observed h a e t := by
  unfold observe at ok
  split at ok
  · cases ok;exact .null
  · exact .pair (compared ok)
  · cases ok

def step (f : Header) (h : World) (r : Row) : Option World := do
  let (a,t) ← execute f r.literal h
  let (b,u) ← project t a
  observe u b r.expected

def Step (f : Header) (h : World) (r : Row) (v : World) :=
  ∃ a t b u, Executed f r.literal h a t ∧ LocalResult r.localName (external a) ∧
    Projected t a b u ∧ Observed u b r.expected v

theorem stepped (ok : step f h r = some v) : Step f h r v := by
  obtain ⟨⟨a,t⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨b,u⟩,ran,last⟩ := Assign.bind_some_iff.mp rest
  exact ⟨a,t,b,u,executed hit,bound _ _,projected ran,observed last⟩

def check := RegExpBorrowedText.check step
def Verified := RegExpBorrowedText.Verified Step

theorem verified (ok : check p = true) : Verified p := RegExpBorrowedText.verified stepped ok

end JsProof.Test262.RegExpExecSlice
