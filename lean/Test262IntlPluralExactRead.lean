import Test262IntlDateFractionSyntax
import ObjectIntlOptions

/-!
Two nested for-of loops and the four comparisons on each pair. Numeric fields and tags come from the input. Only the four effect-free diagnostic templates receive special tokens. The nonfinite scalar loop reads its exact three arguments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralExact
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open IntlDateFraction (extra take)
open Intl.Options (ascii)

abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme

def message (range left right : Bool) :=
  if range then
    "`${locale}: ${start} - ${end} as " ++
    (if left then (if right then "BigInts" else "BigInt/Number") else "Number/BigInt") ++
    " resolve to the same category`"
  else "`${locale}: ${number} as a BigInt resolves to the same category`"

def messages := [message false true false,message true true true,
  message true false true,message true true false]

def exponents := [("1e3",3),("1e4",4),("1e5",5),("1e6",6)]

def lex (special : List String) : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,c::cs => do
    let (p,tail) ← (if c = '`' then special.findSome? fun s => extra s (c::cs)
      else if c = '1' then exponents.findSome? fun e => extra e.1 (c::cs)
      else none) <|> Runtime.Lex.read false line c cs
    let t ← lex special fuel p.after tail
    return p.emit line t

def lexAll (s : String) : Result Tokens :=
  match lex messages (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported plural comparison token"

def values (f : Lexeme → Option α) : Nat → Tokens → Option (List α × Tokens)
  | _,⟨.rb,_⟩::⟨.semi,_⟩::t => some ([],t)
  | k+1,⟨v,_⟩::⟨.comma,_⟩::t => do
    let next ← f v
    let (xs,rest) ← values f k t
    return (next::xs,rest)
  | _,_ => none

def numeral : Lexeme → Option Nat
  | .word s => exponents.findSome? (fun e => if e.1 = s then some (10^e.2) else none)
  | .number n => some n
  | _ => none

structure Samples where
  locales : List Text
  numbers : List Nat
  deriving Repr, Lean.ToExpr

def sampling (ts : Tokens) : Option (Samples × Tokens) := do
  let t ← take [.word "const",.word "locales",.eq,.lb] ts
  let (tags,t) ← values (fun | .str s => some s | _ => none) 12 t
  let t ← take [.word "const",.word "numbers",.eq,.lb] t
  let (xs,t) ← values numeral 32 t
  return (⟨tags,xs⟩,t)

def each (v xs : String) : Words :=
  [.word "for",.lp,.word "let",.word v,.word "of",.word xs,.rp,.lc]

def start := each "locale" "locales" ++ [.word "let",.word "pl",.eq,.word "new",.word "Intl",
  .dot,.word "PluralRules",.lp,.word "locale",.rp,.semi]

def call (range : Bool) (args : Words) :=
  [.word "pl",.dot,.word (if range then "selectRange" else "select"),.lp] ++ args ++ [.rp]

def pair (a b : Words) := call true (a ++ [.comma] ++ b)
def baseline := each "start" "numbers" ++ each "end" "numbers" ++
  [.word "let",.word "expected",.eq] ++ pair [.word "start"] [.word "end"] ++ [.semi]

def assertion (actual expected : Words) (message : String) : Words :=
  [.word "assert",.dot,.word "sameValue",.lp] ++ actual ++ [.comma] ++ expected ++
    [.comma,.word message,.rp,.semi]

def cast (n : String) (big : Bool) : Words :=
  if big then [.word "BigInt",.lp,.word n,.rp] else [.word n]

def comparison (left right : Bool) :=
  assertion (pair (cast "start" left) (cast "end" right)) [.word "expected"] (message true left right)

def loop (range : Bool) :=
  start ++ if range then baseline ++ comparison true true ++ comparison false true ++
    comparison true false ++ [.rc,.rc,.rc]
  else each "number" "numbers" ++ assertion (call false (cast "number" true))
    (call false (cast "number" false)) (message false true false) ++ [.rc,.rc]

def specials : Words :=
  [.word "var",.word "invalidValues",.eq,.lb,.word "NaN",.comma,.word "Infinity",.comma,
    .minus,.word "Infinity",.rb,.semi,.word "var",.word "pr",.eq,.word "new",.word "Intl",
    .dot,.word "PluralRules",.lp,.rp,.semi,.word "invalidValues",.dot,.word "forEach",.lp,
    .word "function",.lp,.word "value",.rp,.lc,.word "assert",.dot,.word "sameValue",.lp,
    .word "pr",.dot,.word "select",.lp,.word "value",.rp,.comma,.str (ascii "other"),.rp,
    .semi,.rc,.rp,.semi]

inductive Program where
  | special
  | compare (range : Bool) (samples : Samples)
  deriving Repr, Lean.ToExpr

def parse (ts : Tokens) : Option Program := do
  if (take specials ts).any List.isEmpty then return .special
  let (samples,t) ← sampling ts
  if (take (loop false) t).any List.isEmpty then return .compare false samples
  let [] ← take (loop true) t | none
  return .compare true samples
end JsProof.Test262.IntlPluralExact
