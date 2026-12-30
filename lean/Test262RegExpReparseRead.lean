import Test262RegExpReparseRun

/-! Only a single escaped ASCII punctuation mark is admitted. The
legacy initializer and the strict rejection are checked separately. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.RegExpReparse
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open RegExpMatch (resolve Resolved Lookup resolved)
open RegExpRecompile (Machine initial runtime allocate allocated Allocated method ports
  original codes ReadsFlags readsFlags)
open Objects.RegExpRecompile (Compiled compile compiled_iff Exit)
open RegExpInstantiate (dispatch Dispatched dispatched)
open RegExpModifier (Source createRx Entered entered)
open RegExpFlagArgument (ops mode)
open RegExpContext (Literal)
open RegExpRecompile (realm)
open StringScripts (World)
abbrev lexAll := RegExpArrowScan.lexAll

def expression : Reader (String × Bool)
  | .word "RegExp" :: .lp :: .word raw :: ts => some ((raw,false),ts)
  | .word "new" :: .word "RegExp" :: .lp :: .word raw :: ts => some ((raw,true),ts)
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let .word "assert" :: .dot :: .word "throws" :: .lp :: .word error :: .comma ::
    .lp :: .rp :: .word "=>" :: ts := ts.map Lex.Token.kind | none
  guard (error = "SyntaxError" ∨ error = "TypeError")
  let ((raw,b),[.comma,.text flags,.rp,.rp,.semi]) ← expression ts | none
  let x ← RegExpModifier.spelling raw
  let [92,c] := x.pattern | none
  guard (33 ≤ c ∧ c < 127 ∧ ¬ StringFlags.permits c = true)
  guard (flags = [117] ∧ (RegExpModifier.compile x).isSome = true)
  return ⟨⟨x,false⟩,b,flags,error == "SyntaxError"⟩

end JsProof.Test262.RegExpReparse
