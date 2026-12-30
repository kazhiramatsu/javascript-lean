import Test262StringReplaceCoerceCall

/-! With an object search term, the converter is allocated first.
With a RegExp search term, the literal is evaluated before the numeric
wrapper and the replacement object is allocated afterwards. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringReplaceCoerce
open Objects
open Values (Number Text Datum)
open StringScripts (World State operations)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open StringPatternBorrow (numberProto objectId numbers Frame)

open RegExpProtocol (Instance)

inductive Plan where
  | search (pat : RegExpSyntax.Literal) (replacement : RoundMV.Literal)
  | replacement (pat : RegExpSyntax.Literal)
  deriving Lean.ToExpr

inductive Argument where
  | search (pat : RegExpSyntax.Literal) (replacement : Number)
  | replacement (re : Instance)

structure Invocation where
  recv : ObjectId
  ordinaryId : ObjectId
  term : Argument

def prepare (l : RoundMV.Literal) : Plan → Option (Invocation × World)
  | .search p y => do
    let (i,h) := issue initial
    let (v,t) ← borrow .search h l
    let u ← StringPatternBorrow.select (receiver v) .replace t
    return (⟨v,i,.search p (← RoundMV.evaluate y)⟩,u)
  | .replacement p => do
    let (r,h) := StringPattern.create p initial
    let (v,t) ← borrow .replacement h l
    let (i,u) := issue t
    let w ← StringPatternBorrow.select (receiver v) .replace u
    return (⟨v,i,.replacement r⟩,w)

inductive Prepared (l : RoundMV.Literal) : Plan → Invocation → World → Prop where
  | search : Issued initial i h → Borrowed .search h l v t →
      StringPatternBorrow.Selected (receiver v) .replace t u →
      RoundMV.Stable y n → Prepared l (.search p y) ⟨v,i,.search p n⟩ u
  | replacement : StringPattern.Created p initial r h → Borrowed .replacement h l v t →
      Issued t i u → StringPatternBorrow.Selected (receiver v) .replace u w →
      Prepared l (.replacement p) ⟨v,i,.replacement r⟩ w

theorem prepared (ok : prepare l a = some (x,h)) : Prepared l a x h := by
  cases a with
  | search =>
    obtain ⟨⟨v,t⟩,b,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,lookup,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,literal,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact .search (issued initial) (borrowed b) (StringPatternBorrow.selected lookup)
      (RoundMV.evaluate_iff.mp literal)
  | replacement p =>
    obtain ⟨⟨v,t⟩,b,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,lookup,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact .replacement (StringPattern.created p initial) (borrowed b) (issued t)
      (StringPatternBorrow.selected lookup)

end JsProof.Test262.StringReplaceCoerce
