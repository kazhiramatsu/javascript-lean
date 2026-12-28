import Test262RegExpTextCall
import Test262RegExpGroupViewArrays

/-! Match returns null or an actual array. A single match includes its
extra properties. Global collection instead stores just matched text.
The comparison helper reads only length and the corresponding elements. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTextMatch
open Objects
open RegExpBorrowedText (Header Literal prepare Prepared)
open RegExpProtocol (Kind)
open RegExpMatch (resolve Resolved resolved)
open StringScripts (World State)
open Values (Datum)
open RegExpGroupView (checkArray ComparedTo compared)

inductive Expected where
  | null
  | array (elements : List Datum)
  deriving Lean.ToExpr

structure Row where
  literal : Literal
  expected : Expected
  deriving Lean.ToExpr

abbrev Program := RegExpBorrowedText.Script Row

def inspect : Expected → Outcome State Objects.Value → Option World
  | .null,(.normal (.primitive .null),h) => some h
  | .array xs,(.normal (.object i),h) => checkArray h i xs
  | _,_ => none

inductive Observed : Expected → Outcome State Objects.Value → World → Prop where
  | null : Harness.same .null .null = true → Observed .null (.normal (.primitive .null),h) h
  | array : ComparedTo h i xs u → Observed (.array xs) (.normal (.object i),h) u

theorem observed (ok : inspect e out = some u) : Observed e out u := by
  unfold inspect at ok
  split at ok
  · cases ok;exact .null rfl
  · exact .array (compared ok)
  · cases ok

def step (f : Header) (h : World) (r : Row) : Option World := do
  let (x,t) ← prepare f h r.literal
  if resolve t Kind.matches.loan then
    let out ← Objects.RegExpMatches.run x.ops t x.self f.input
    inspect r.expected out
  else none

def Step (f : Header) (h : World) (r : Row) (u : World) :=
  ∃ x t out, Prepared f h r.literal x t ∧ Resolved t Kind.matches.loan ∧
    Objects.RegExpMatches.Executed x.ops t x.self f.input out ∧ Observed r.expected out u

theorem stepped : RegExpBorrowedText.Sound step Step := by
  intro f h r u ok
  obtain ⟨⟨x,t⟩,ready,rest⟩ := Assign.bind_some_iff.mp ok
  dsimp only at rest
  split at rest
  next yes =>
    obtain ⟨out,called,done⟩ := Assign.bind_some_iff.mp rest
    exact ⟨x,t,out,RegExpBorrowedText.prepared ready,resolved yes,Objects.RegExpMatches.run_iff.mp called,
      observed done⟩
  next => cases rest

def check := RegExpBorrowedText.check step
def Verified := RegExpBorrowedText.Verified Step

theorem verified (ok : check p = true) : Verified p := RegExpBorrowedText.verified stepped ok

end JsProof.Test262.RegExpTextMatch
