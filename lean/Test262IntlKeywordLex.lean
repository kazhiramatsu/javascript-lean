import Test262IntlKeywordProgram
import Test262IntlNumeralLex

/-!
The ternary and loop test use single contiguous punctuators. All template
strings have to match the recognized binding references exactly, including
the diagnostic arguments. Strings in the tables are decoded UTF-16.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlKeyword
open Values Objects


open Intl.Options (ascii)
open PromiseMethod (take)
abbrev Tokens := Runtime.Tokens

namespace Read
abbrev K := Intl.Keyword.Field
abbrev Words := List Runtime.Lexeme
abbrev template := IntlNumeral.Read.template

def piece (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c with
  | '?' => some (.symbol (.word "#?"),cs)
  | '<' => some (.symbol (.word "#<"),cs)
  | _ => IntlNumeral.Read.sourceToken line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,c :: cs => do
    let (part,more) ← piece line c cs
    let tail ← scan n part.after more
    return part.emit line tail

def strings : Nat → Tokens → Option (List Text × Tokens)
  | 0,_ => none
  | _+1,⟨.rb,_⟩::ts => some ([],ts)
  | _+1,⟨.str x,_⟩::⟨.rb,_⟩::ts => some ([x],ts)
  | n+1,⟨.str x,_⟩::⟨.comma,_⟩::ts => do
    let (xs,t) ← strings n ts
    return (x::xs,t)
  | _,_ => none

def pairs : Nat → Tokens → Option (Lines × Tokens)
  | 0,_ => none
  | _+1,⟨.rb,_⟩::ts => some ([],ts)
  | n+1,⟨.lb,_⟩::⟨.str x,_⟩::⟨.comma,_⟩::⟨.str y,_⟩::⟨.rb,_⟩::ts => do
    if let ⟨.rb,_⟩::rest := ts then return ([(x,y)],rest)
    let (tail,t) ← pairs n (← take [.comma] ts)
    return ((x,y)::tail,t)
  | _,_ => none

def each (name collection : String) : Words :=
  [.word "for",.lp,.word "let",.word name,.word "of",.word collection,.rp,.lc]

def construct : Words := [.word "new",.word "Intl",.dot,.word "Locale",.lp]

def call (method : String) : Words := [.word "assert",.dot,.word method,.lp]

def same := call "sameValue"

def declaration (name : String) : Words := [.word "const",.word name,.eq,.lb]

def bindName (name : String) : Words := [.word "let",.word name,.eq]

def defaultSemi (ts : Tokens) : Option Tokens :=
  match ts with
  | ⟨.semi,_⟩::t => some t
  | ⟨_,true⟩::_ => some ts
  | _ => none

end Read

def lexAll (body : String) : Result Tokens :=
  match Read.scan (body.utf8ByteSize+1) false (bytes body) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported Locale keyword token"
end JsProof.Test262.IntlKeyword
