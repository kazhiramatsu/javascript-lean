import Test262StringSplitEvalLex

/-! Direct eval uses the exact decoded source string. Its only visible
free reference beyond the intrinsic undefined and NaN names is the
script's declared regexp. The same classifier is used for both modes. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 4400000
namespace JsProof.Test262.StringSplitEval
open Objects
open Values (Text Number Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter)
open PrimitiveHome (key)
open RegExpModifier (Source createRx entered Entered)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpSymbolSplit (clone ops)
open RegExpTemplate (text)

def parse (s : Text) : Option Call := do
  let cs ← RegExpFault.ascii s
  let ts ← lex cs
  syntaxOf ts

def Parsed (s : Text) (c : Call) :=
  ∃ cs ts, cs.map Char.toNat = s ∧ lex cs = some ts ∧ syntaxOf ts = some c

theorem parsed (ok : parse s = some c) : Parsed s c := by
  obtain ⟨cs,exact,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨ts,read,code⟩ := Assign.bind_some_iff.mp rest
  exact ⟨cs,ts,(RegExpFault.exact_input exact).1,read,code⟩

structure Row where
  code : Text
  want : List Datum
  deriving Repr, Lean.ToExpr

def accept (saved : Text) (r : Row) :=
  match parse r.code with
  | none => false
  | some c => agrees saved c r.want

def Accepted (saved : Text) (r : Row) :=
  ∃ c, Parsed r.code c ∧ ComparedAll saved c r.want

theorem accepted (ok : accept saved r = true) : Accepted saved r := by
  unfold accept at ok
  split at ok
  next => cases ok
  next c code => exact ⟨c,parsed code,observed ok⟩

end JsProof.Test262.StringSplitEval
