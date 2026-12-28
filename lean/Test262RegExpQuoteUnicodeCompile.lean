import ObjectRegExpQuotationUnicode
import Test262RegExpQuote
import Test262RegExpUnicodeLiteral

/-! A nonempty sequence of fixed Unicode escapes, or a single
braced escape. A leading and trailing surrogate written as adjacent
fixed escapes contribute one code point. Two separately braced
surrogates never enter that pairing rule. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpQuoteUnicode
open Objects
open Values (Text)
open RegExpSyntax (Chars)
open RegExpCore (Code)
open RegExpQuotation (Implementation Admitted Same)
open RegExpDisplay (Original)
open RegExpQuote (Family)

def decode : Chars → Option Text
  | [] => none
  | '\\' :: 'u' :: '{' :: rest => do
    let (units,n) ← Text.chunk '\\' ('u' :: '{' :: rest)
    guard (n = rest.length + 2)
    return units
  | cs => RegExpUnicodeLiteral.escapes cs

def pattern (units : Text) : Code :=
  let points := RegExpUnicode.points (Strings.Iteration.split units)
  ⟨RegExpUnicodeLiteral.sequence points,0,false,false,false⟩

def content (s : Text) : Option Text := do
  let cs ← RegExpFault.ascii s
  guard (cs.length ≤ 512)
  decode cs

def compile (s f : Text) : Option Code := do
  guard (f = [117])
  return pattern (← content s)

def family : Family Code :=
  ⟨compile,fun q => ⟨q.pattern,List.replicate q.captures none,q.global,true⟩⟩

def reference : Implementation Code :=
  ⟨fun x => x.pattern,fun s => do
    let x ← RegExpQuote.split s
    compile x.pattern x.flags⟩

def witness (x : Original) (p : Code) :=
  Strings.allowed (reference.render x) && Strings.allowed (reference.program x) &&
    decide (reference.parse (reference.program x) = some p)

theorem example_exists (ok : witness x p = true) : Admitted Same reference x p p := by
  obtain ⟨size,reader⟩ := Bool.and_eq_true_iff.mp ok
  exact RegExpQuotation.admitted _ _ _ (Same.refl _) size (of_decide_eq_true reader)

theorem compiled_as (ok : content s = some units) :
    compile s [117] = some (pattern units) := by rw [compile,ok];rfl

theorem same_units (a : content s = some units) (b : content t = some units) :
    compile s [117] = compile t [117] := (compiled_as a).trans (compiled_as b).symm

theorem flags (ok : compile s f = some p) : f = [117] := by
  by_cases eq : f = [117]
  · exact eq
  · rw [compile,guard,ite_eq_right eq] at ok;cases ok

end JsProof.Test262.RegExpQuoteUnicode
