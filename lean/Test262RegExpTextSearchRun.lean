import Test262RegExpTextCall

/-! Call the borrowed search method with the literal as this. Compare
its completion with an independently parsed Number expected value. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTextSearch
open Objects
open RegExpBorrowedText (Header Literal prepare Prepared)
open RegExpProtocol (Kind inspect Observed observed)
open RegExpMatch (resolve Resolved resolved)
open StringScripts (World)

structure Row where
  literal : Literal
  expected : Values.Number
  deriving Lean.ToExpr

abbrev Program := RegExpBorrowedText.Script Row

def step (f : Header) (h : World) (r : Row) : Option World := do
  let (x,t) ← prepare f h r.literal
  if resolve t Kind.search.loan then
    let out ← Objects.RegExpQuery.run x.ops.exec t x.self f.input
    inspect (.same (.number r.expected)) out
  else none

def Step (f : Header) (h : World) (r : Row) (u : World) :=
  ∃ x t out, Prepared f h r.literal x t ∧ Resolved t Kind.search.loan ∧
    Objects.RegExpQuery.Executed x.ops.exec t x.self f.input out ∧
    Observed (.same (.number r.expected)) out u

theorem stepped : RegExpBorrowedText.Sound step Step := by
  intro f h r u ok
  obtain ⟨⟨x,t⟩,ready,rest⟩ := Assign.bind_some_iff.mp ok
  dsimp only at rest
  split at rest
  next yes =>
    obtain ⟨out,called,done⟩ := Assign.bind_some_iff.mp rest
    exact ⟨x,t,out,RegExpBorrowedText.prepared ready,resolved yes,Objects.RegExpQuery.run_iff.mp called,
      observed done⟩
  next => cases rest

def check := RegExpBorrowedText.check step
def Verified := RegExpBorrowedText.Verified Step

theorem verified (ok : check p = true) : Verified p := RegExpBorrowedText.verified stepped ok

end JsProof.Test262.RegExpTextSearch
