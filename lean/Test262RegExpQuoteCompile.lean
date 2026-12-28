import Test262RegExpQuoteCall
import Test262RegExpDelimiterScan
import Test262RegExpNameCreate

/-! A concrete quoting witness covers the empty grammar, literal
slash, line breaks and directly reusable printable patterns.
The same parser compiles the constructed input and the re-evaluated
literal. Failure to find a witness is not a negative syntax verdict. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpQuote
open Objects
open Values (Text)
open RegExpCore (Code)
open RegExpDisplay (Original)
open RegExpQuotation (Implementation Admitted Same)
open RegExpSyntax (Chars)

def content : Chars → Chars
  | ['\\','/'] => ['/']
  | cs => cs

def compile (s f : Text) : Option Code := do
  guard f.isEmpty
  let cs ← RegExpFault.ascii s
  guard (cs.length ≤ 512)
  let (pattern,n,[]) ← RegExpSyntax.expression false cs.length .empty 0 (content cs) | none
  guard (pattern.slots.length = n ∧ n < Arrays.maxLength)
  return ⟨pattern,n,false,false,false⟩

def render (x : Original) : Text :=
  match x.pattern with
  | [] => RegExpDisplay.empty
  | [47] => [92,47]
  | [10] => [92,110]
  | [13] => [92,114]
  | s => s

def split (s : Text) : Option Original := do
  let '/' :: xs ← RegExpFault.ascii s | none
  let (raw,flags) ← RegExpDelimiterScan.splitBody xs
  return ⟨raw.map Char.toNat,flags.map Char.toNat⟩

def reference : Implementation Code :=
  ⟨render,fun s => do
    let x ← split s
    compile x.pattern x.flags⟩

def witness (x : Original) (p : Code) :=
  Strings.allowed (reference.render x) && Strings.allowed (reference.program x) &&
    decide (reference.parse (reference.program x) = some p)

theorem example_exists (ok : witness x p = true) : Admitted Same reference x p p := by
  obtain ⟨size,reader⟩ := Bool.and_eq_true_iff.mp ok
  exact RegExpQuotation.admitted _ _ _ (Same.refl _) size (of_decide_eq_true reader)

theorem exact_split (ok : split s = some x) :
    ∃ cs fs, s = ('/' :: cs ++ '/' :: fs).map Char.toNat ∧
      x.pattern = cs.map Char.toNat ∧ x.flags = fs.map Char.toNat := by
  obtain ⟨chars,ascii,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next =>
    obtain ⟨⟨cs,fs⟩,done,last⟩ := Assign.bind_some_iff.mp rest
    cases last
    have head := (RegExpFault.exact_input ascii).1
    rw [RegExpDelimiterScan.exact_split done] at head
    exact ⟨cs,fs,head.symm,rfl,rfl⟩
  next => cases rest

end JsProof.Test262.RegExpQuote
