import FlowClassStringAtResult

/-! The parser consumes an explicit first assertion before the repetition. Exclude empty tests by inverting the reader at each token boundary. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringAtPrimitive.AtFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Linear (machine effect sequence expectTrue Confirms insist insisting)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V fire fires)
open StringFunctionText (start fn heap)
open StringCalls.LoopFlow (fixed obtainMethod obtained)
open CallableNumeric (Marked)

open TypedArrayBrands (Tokens)
open StringPattern.Parser (safe restricted)

private def binding (kind : Text) : Tokens → Option Program
  | .word "let"::.word id::.gt::.text s::.semi::t => do
      guard (safe id)
      let (q,t) ← row id t
      return ⟨kind,s,q::(← rows id t.length t)⟩
  | _ => none

private def prototype : Tokens → Option Program
  | .word "prototype"::.dot::.word "at"::.comma::.text kind::.rp::.semi::t => binding kind t
  | _ => none

private def initialTest : Tokens → Option Program
  | .word "assert"::.dot::.word "sameValue"::.lp::.word "typeof"::.word "String"::.dot::t =>
    prototype t
  | _ => none

theorem nonempty {ts p} (hit : parse ts = some p) : p.rows ≠ [] := by
  intro empty
  change Option.bind (guard (restricted ts)) (fun _ => initialTest (ts.map Lex.Token.kind)) =
    some p at hit
  obtain ⟨_,_,next⟩ := Assign.bind_some_iff.mp hit
  suffices initialTest (ts.map Lex.Token.kind) = none by rw [this] at next; cases next
  apply initialTest.eq_2
  intro tail shape
  rw [shape,initialTest.eq_1] at next
  suffices prototype tail = none by rw [this] at next; cases next
  apply prototype.eq_2
  intro kind rest shape
  cases shape
  rw [prototype.eq_1] at next
  suffices binding kind rest = none by rw [this] at next; cases next
  apply binding.eq_2
  intro id s tokens shape
  cases shape
  rw [binding.eq_1] at next
  obtain ⟨_,_,after⟩ := Assign.bind_some_iff.mp next
  obtain ⟨⟨_,_⟩,_,last⟩ := Assign.bind_some_iff.mp after
  obtain ⟨_,_,done⟩ := Assign.bind_some_iff.mp last
  cases done
  cases empty

end JsProof.Test262.StringAtPrimitive.AtFlow
