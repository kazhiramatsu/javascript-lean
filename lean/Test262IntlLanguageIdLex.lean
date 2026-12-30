import Test262IntlLanguageIdProgram
import Test262IntlUnicodeKeysRead

/-!
A complete table entry is either a supported primitive or a zero-argument
method returning a String. The return before the closing brace is restricted
to one line. The exact || and template tokens share the Unicode-key lexer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLanguageId
open Values Objects


open Intl.LanguageId (Input)
open Intl.Options (ascii)
open PromiseMethod (take)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlUnicodeKeys.lexAll

namespace Read
abbrev Words := List Runtime.Lexeme
abbrev template := IntlKeyword.Read.template
abbrev same := IntlKeyword.Read.same
abbrev construct := IntlKeyword.Read.construct
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def operand : Reader Input
  | ⟨.str t,_⟩::ts => some (.text t,ts)
  | ⟨.word "undefined",_⟩::ts => some (.missing,ts)
  | ⟨.word "null",_⟩::ts => some (.nil,ts)
  | ⟨.number 554,_⟩::ts => some (.code,ts)
  | ⟨.lc,_⟩::ts => do
    let ⟨.str s,false⟩::t ← take [.word "toString",.lp,.rp,.lc,.word "return"] ts | none
    return (.hook s,← take [.rc,.rc] t)
  | _ => none

def pair (ts : Tokens) : Option (Piece × Tokens) := do
  let (x,t) ← operand (← take [.lb] ts)
  let t ← take [.comma] t
  let (v,t) ← match t with
    | ⟨.str s,_⟩::u => some (some s,u)
    | ⟨.word "undefined",_⟩::u => some (none,u)
    | _ => none
  return ((x,v), ← take [.rb] t)

def array (read : Reader α) : Nat → Reader (List α)
  | 0,ts => do return ([],← take [.rb,.semi] ts)
  | n+1,ts => do
    let (x,t) ← read ts
    let (xs,t) ← array read n (← take [.comma] t)
    return (x::xs,t)

def header (v : String) : Words := [.word "const",.word v,.eq,.lb]

def loop (label varName : String) : Words :=
  [.word "for",.lp,.word "const",.lb,.word varName,.comma,.word "expected",.rb,
   .word "of",.word label,.rp,.lc]

def thrown (tag : String) (missing := false) : Words :=
  let value : Words := if missing then [.colon,.word "undefined"] else []
  [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,.lp,.rp,.arrow] ++
    construct ++ [.str (ascii tag),.comma,.lc,.word "language"] ++ value ++ [.rc,.rp,.rp,.semi]

def suffix : Words := [.rp,.dot,.word "toString",.lp,.rp,.comma]

end Read
end JsProof.Test262.IntlLanguageId
