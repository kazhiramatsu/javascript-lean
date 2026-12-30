import Test262IntlKeywordLex
import Test262IntlPreferenceTypes

/-!
Only the custom method bodies shown by the supported conversion rules
are accepted. Both returns are line restricted. Numeric and string inputs
have separate syntaxes, preserving the distinction between false and "false".
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPreference
open Values Objects


open Intl.Preference
open Intl.Options (ascii)
open PromiseMethod (take)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlKeyword.lexAll

namespace Read
abbrev Words := List Runtime.Lexeme
abbrev template := IntlKeyword.Read.template
abbrev same := IntlKeyword.Read.same
abbrev construct := IntlKeyword.Read.construct
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def method (name : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word name,.lp,.rp,.lc,.word "return"] ts
  guard (PromiseMethod.sameLine t)
  return t

def word : Reader Word
  | ⟨.str s,_⟩::t => some (.text s,t)
  | ⟨.word "false",_⟩::t => some (.no,t)
  | ⟨.lc,_⟩::t => do
    let t ← method "toString" t
    let ⟨x,_⟩::t := t | none
    let t ← take [.semi,.rc,.rc] t
    match x with
    | .word "false" => return (.customNo,t)
    | .str s => guard (s = ascii "h24"); return (.customHour,t)
    | _ => none
  | _ => none

def numericItem : Reader Item
  | ⟨.word "false",_⟩::t => some (.no,t)
  | ⟨.word "true",_⟩::t => some (.yes,t)
  | ⟨.word "null",_⟩::t => some (.nil,t)
  | ⟨.number 0,_⟩::t => some (.zero,t)
  | ⟨.tenths 0 5,_⟩::t => some (.half,t)
  | ⟨.str s,_⟩::t => do
    if s = ascii "true" then return (.trueText,t)
    guard (s = ascii "false")
    return (.falseText,t)
  | ⟨.lc,_⟩::t => do
    let t ← method "valueOf" t
    return (.hook,← take [.word "false",.semi,.rc,.rc] t)
  | _ => none

def boolean : Reader Bool
  | ⟨.word "true",_⟩::t => some (true,t)
  | ⟨.word "false",_⟩::t => some (false,t)
  | _ => none

def pair (ts : Tokens) : Option ((Item × Bool) × Tokens) := do
  let (x,t) ← numericItem (← take [.lb] ts)
  let (b,t) ← boolean (← take [.comma] t)
  return ((x,b),← take [.rb] t)

def items (read : Reader α) : Nat → Reader (List α)
  | 0,ts => do return ([],← take [.rb] ts)
  | n+1,ts => do
    let (x,t) ← read ts
    let (xs,t) ← items read n (← take [.comma] t)
    return (x::xs,t)

def table : Form → String
  | .cycle => "validHourCycleOptions"
  | .casing => "validCaseFirstOptions"

def header (s : String) : Words := [.word "const",.word s,.eq,.lb]
def comparison (tag : Intl.Preference.Tag) (field : String)
    (getter : Bool) (msg : String) : Words :=
  let endCall : Words := if getter then [Runtime.Lexeme.word field,.comma,.word "expected"]
    else [.word "toString",.lp,.rp,.comma,.word "expect"]
  same ++ construct ++ [.str (ascii tag.input),.comma,.lc,.word field,.rc,.rp,.dot] ++
    endCall ++ [.comma,template msg,.rp,.semi]

end Read
end JsProof.Test262.IntlPreference
