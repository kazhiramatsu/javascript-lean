import Test262IntlSubclassMethodValues
import Test262PromiseMethodLex

/-!
Only the single three-place decimal is added to Runtime.Lex. A sentinel
outside IdentifierName represents this spelling, and a following comma is
required. Each branch consumes the complete program including both actual
receiver names and either the getter reference or the explicit select.bind.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSubclassMethod
open Values Objects


open PromiseMethod (take)
open Intl.SubclassMethod
open Intl.Options (ascii)
abbrev Tokens := Runtime.Tokens

private def piece (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '1','2'::'3'::'4'::'5'::'6'::'.'::'7'::'8'::'9'::','::more =>
    some (.symbol (.word "#fraction"),','::more)
  | _,_ => PromiseMethod.extra line c cs

private def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,c :: cs => do
    let (part,more) ← piece line c cs
    let tail ← scan n part.after more
    return part.emit line tail

def lexAll (body : String) : Result Tokens :=
  let chars := bytes body
  match scan (chars.length+1) false chars with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported Intl subclass method token"

namespace Read

abbrev Words := List Runtime.Lexeme

def data : Program → Words
  | .getter .collator =>
    [.str (ascii "A"),.comma,.str (ascii "C"),.comma,.str (ascii "E"),.comma,
     .str (ascii "B"),.comma,.str (ascii "D"),.comma,.str (ascii "F")]
  | .getter .date =>
    [.word "new",.word "Date",.lp,.number 0,.rp,.comma,.word "Date",.dot,.word "now",.lp,.rp,
     .comma,.word "new",.word "Date",.lp,.word "Date",.dot,.word "parse",.lp,
     .str (ascii whenText),.rp,.rp]
  | .getter .number =>
    [.number 0,.comma,.number 1,.comma,.minus,.number 1,.comma,.minus,.word "#fraction",
     .comma,.minus,.word "Infinity",.comma,.word "NaN"]
  | .plural => [.number 1,.comma,.number 5,.comma,.number 12]

def suffix : Program → String
  | .getter .collator => "Sorted"
  | .getter _ => "Formatted"
  | .plural => "Selected"

def child : Program → String
  | .getter .collator => "collator"
  | .getter _ => "format"
  | .plural => "pr"

def apply (p : Program) (who : String) (first : Bool) : Words :=
  let sort := p = .getter .collator
  let copy : Words := if sort ∧ first = true then [.dot,.word "slice",.lp,.rp] else []
  let bind : Words := if p = .plural then [.dot,.word "bind",.lp,.word who,.rp] else []
  [.word "a"] ++ copy ++ [.dot,.word (if sort then "sort" else "map"),.lp,
    .word who,.dot,.word p.key] ++ bind ++ [.rp,.semi]

def rest (p : Program) (ts : Tokens) : Option Tokens := do
  let name := p.service.name
  let ref := "reference" ++ name
  let expected := "reference" ++ suffix p
  let cls := "My" ++ name
  let t ← take (data p ++ [.rb,.semi,.word "var",.word ref,.eq,.word "new",
    .word "Intl",.dot,.word name,.lp,.word "locales",.rp,.semi,.word "var",.word expected,.eq]) ts
  let t ← take (apply p ref true) t
  let t ← take [.word "class",.word cls,.word "extends",.word "Intl",.dot,.word name,.lc,
    .word "constructor",.lp,.word "locales",.comma,.word "options",.rp,.lc,
    .word "super",.lp,.word "locales",.comma,.word "options",.rp,.semi,.rc,.rc] t
  let t ← take [.word "var",.word (child p),.eq,.word "new",.word cls,.lp,.word "locales",.rp,.semi] t
  let t ← if p = .getter .collator then some t else take [.word "var",.word "actual",.eq] t
  let t ← take (apply p (child p) false) t
  let actual := if p = .getter .collator then "a" else "actual"
  take [.word "assert",.dot,.word "compareArray",.lp,.word actual,.comma,.word expected,.rp,.semi] t

end Read

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "locales",.eq,.lb,.str (ascii "tlh"),.comma,
    .str (ascii "id"),.comma,.str (ascii "en"),.rb,.semi,.word "var",.word "a",.eq,.lb] ts
  let p ← match t with
    | ⟨.str _,_⟩::_ => some (Family.getter .collator)
    | ⟨.word "new",_⟩::_ => some (.getter .date)
    | ⟨.number 0,_⟩::_ => some (.getter .number)
    | ⟨.number 1,_⟩::_ => some .plural
    | _ => none
  let [] ← Read.rest p t | none
  return p
end JsProof.Test262.IntlSubclassMethod
