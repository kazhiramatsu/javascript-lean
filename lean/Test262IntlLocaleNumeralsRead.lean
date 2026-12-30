import Test262IntlLocaleNumeralsObserved
import Test262IntlDateFractionSyntax

/-!
Parse the entire ordered suite. Read literal diagnostics without interpreting
their wording. Repeated identifiers must refer to the corresponding local.
The grammar never accepts a replacement for > -1 or a non-literal argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleNumerals
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open Intl.Options (ascii)
open IntlDateFraction (take)
abbrev Tokens := Runtime.Tokens

def next (line : Bool) (c : Char) (cs : List Char) : Option (Runtime.Lex.Part × List Char) :=
  if c = '>' then some (.symbol (.word ">"),cs) else Runtime.Lex.read false line c cs

def lex : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,c::cs => do
    let (p,tail) ← next line c cs
    let t ← lex fuel p.after tail
    return p.emit line t

def lexAll (s : String) : Result Tokens :=
  match lex (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported Locale numbering systems token"

def label : Tokens → Option (Text × Tokens)
  | ⟨.comma,_⟩::⟨.str msg,_⟩::⟨.rp,_⟩::⟨.semi,_⟩::ts => some (msg,ts)
  | _ => none

def create (l : Locale) : List Lexeme :=
  [.word "new",.word "Intl",.dot,.word "Locale",.lp,.str l.tag.raw,.rp,
   .dot,.word "getNumberingSystems",.lp,.rp]

def read (l : Locale) (ts : Tokens) : Option (List Text × Tokens) := do
  match other l with
  | none =>
    let ts ← take ([.word "assert",.dot,.word "compareArray",.lp] ++ create l ++
      [.comma,.lb,.str (primary l),.rb]) ts
    let (msg,ts) ← label ts
    return ([msg],ts)
  | some x =>
    let name := Lexeme.word l.tag.name
    let ts ← take ([.word "const",name,.eq] ++ create l ++
      [.semi,.word "assert",.dot,.word "sameValue",.lp,name,.lb,.number 0,.rb,.comma,
        .str (primary l)]) ts
    let (first,ts) ← label ts
    let ts ← take [.word "assert",.lp,name,.dot,.word "indexOf",.lp,.str x,.rp,
      .word ">",.minus,.number 1] ts
    let (second,ts) ← label ts
    return ([first,second],ts)

def ordered : List Locale → Tokens → Option (List Text)
  | [],[] => some []
  | [],_ => none
  | l::ls,ts => do
    let (msg,ts) ← read l ts
    return msg ++ (← ordered ls ts)

structure Program where
  labels : List Text
  deriving Lean.ToExpr, Repr, DecidableEq

def parse (ts : Tokens) : Option Program := (ordered study ts).map Program.mk
end JsProof.Test262.IntlLocaleNumerals
