import Test262StringReplacePlainArguments

/-! One expression, including the selection of the built-in method.
The argument expressions cannot observe this or escape closures. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringReplacePlain
open Objects
open Values (Text Datum)
open StringScripts (World State operations)
open StringPatternBorrow (Frame)

structure Program where
  receiver : Subject
  search : Query
  replacement : Replacement
  expected : Text
  deriving Lean.ToExpr

structure Invocation where
  self : Objects.Value
  pattern : Objects.Value
  item : Offered

def prepare (p : Program) : Option (Invocation × World) := do
  let h ← setup p.replacement
  let (f,t) ← receive h p.receiver
  let u ← StringPatternBorrow.select f .replace t
  let (q,a) := query u p.search
  let (v,b) ← offer a p.replacement
  return (⟨f.receiver,q,v⟩,b)

def Prepared (p : Program) (x : Invocation) (b : World) :=
  ∃ h f t u a, Started p.replacement h ∧ Received h p.receiver f t ∧
    StringPatternBorrow.Selected f .replace t u ∧ Queried u p.search x.pattern a ∧
    Supplied a p.replacement x.item b ∧ x.self = f.receiver

theorem prepared (ok : prepare p = some (x,b)) : Prepared p x b := by
  obtain ⟨h,initial,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨f,t⟩,recv,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,sel,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨v,a⟩,last,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨_,_,_,_,_,started initial,received recv,StringPatternBorrow.selected sel,
    queried u p.search,supplied last,rfl⟩

end JsProof.Test262.StringReplacePlain
