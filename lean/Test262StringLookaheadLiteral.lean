import Test262StringProtocolOverride
import Test262RegExpPatternDynamic
import Test262RegExpStrictReset

/-! One forward assertion, positive or negative, with a single literal
operand. Use the same pattern compiler as other context-sensitive atoms. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.StringLookahead
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open RegExpTemplate (text Frame)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (number declare Declared declared)
open Objects.Strings
open RegExpPatternSource (Source enter Entered entered library)
open RegExpStrictReset (Method fetch fetched FoundHook)
open Objects.RegExpContext (Rule)
open StringNormalArgument (method found)

structure Program where
  regexp : String
  literal : Source
  name : String
  subject : Text
  count : Nat
  deriving Lean.ToExpr

abbrev lexAll := RegExpDelimiterScan.lexAll

def permitted : Text → Bool
  | [40,63,61,c,41] | [40,63,33,c,41] => RegExpLiveCursor.simple [c]
  | _ => false

def parse (ts : Lex.Tokens) : Option Program := do
  let [.word "var",.word re,.gt,.word pattern,.semi,.word "var",.word dst,.gt,
       .text subject,.dot,.word "match",.lp,.word arg,.rp,.semi,
       .word "assert",.dot,.word "sameValue",.lp,.word result,.dot,.word "length",
       .comma,.decimal n,.rp,.semi] := ts.map Lex.Token.kind | none
  guard (RegExpCartesian.distinct ["$262","Test262Error"] [re,dst])
  guard (arg = re ∧ result = dst ∧ n ≤ 256)
  let src ← RegExpPatternSource.literal pattern
  guard (permitted src.pattern && decide (src.flags = [103]))
  return ⟨re,src,dst,subject,n⟩

def start (p : Program) : Option (Frame × Rule × World) := do
  let h ← declare RegExpStrictReset.initial [p.regexp,p.name]
  let (x,r,u) ← enter p.literal h
  let t ← place u p.regexp (.object x.id)
  return (x,r,t)

def Started (p : Program) (x : Frame) (r : Rule) (t : World) :=
  ∃ h u, (∀ mode, Declared mode RegExpStrictReset.initial [p.regexp,p.name] h) ∧
    Entered p.literal h x r u ∧ Placed u p.regexp (.object x.id) t

theorem started (ok : start p = some (x,r,t)) : Started p x r t := by
  obtain ⟨h,a,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨_,_,u⟩,c,d⟩ := Assign.bind_some_iff.mp b
  obtain ⟨_,e,f⟩ := Assign.bind_some_iff.mp d
  cases f
  exact ⟨h,u,declared a,entered c,placed e⟩

end JsProof.Test262.StringLookahead
