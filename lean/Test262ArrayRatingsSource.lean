import Test262ArrayRatingsBlocks
import Test262IteratorStreamSyntax
import ObjectArrayLength

/-!
A lossless concrete grammar for the repeated portion of a source.
The fixed row spelling emits both the name used by reduce and the
literal rating read by sort. Nothing is pasted from Test262. The
ordinary scanner handles the complete assertion and method-call tail.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayRatings
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ArraySort.Ratings (Grade group buckets ranked stable_payload sortedRows entry stamp lookup
  address gradeOf identity_preserved unique_permutation)

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
def lexAll := IteratorStream.lexAll

def gradeText : Grade → String
  | .two => "2"
  | .three => "3"
  | .four => "4"

def Row.render (r : Row) : String :=
  "  { name: '" ++ String.ofList (r.name.map Char.ofNat) ++ "', rating: " ++
    gradeText r.grade ++ " },\n"

def introText := "\n\nconst array = [\n"

def rowsText (xs : List Row) :=
  xs.foldl (fun s r => s ++ r.render) introText

structure Source where
  blocks : List Block
  tail : String
  deriving Repr, DecidableEq, Lean.ToExpr

def Source.body (s : Source) := rowsText (expand s.blocks) ++ s.tail

structure Target where
  length : Nat
  compact : Bool
  word : Text
  deriving Repr, DecidableEq, Lean.ToExpr

namespace Read

open KeyedTable.Read (take text)

def same : Parts := [.word "assert",.dot,.word "sameValue",.lp]

def returning : Tokens → Option Tokens
  | ⟨.word "return",_,_⟩::a::t => if a.line then none else some (a::t)
  | _ => none

def callback (t : Tokens) : Option Tokens := do
  let ⟨.word "=>",_,false⟩::t ← take [.word "array",.dot,.word "sort",.lp,.lp,
    .word "a",.comma,.word "b",.rp] t | none
  take [.word "b",.dot,.word "rating",.minus,.word "a",.dot,.word "rating",.rp,.semi] t

def fold (t : Tokens) : Option (Bool × Tokens) := do
  let ⟨.word "=>",_,false⟩::t ← take [.word "const",.word "reduced",.eq,.word "array",
    .dot,.word "reduce",.lp,.lp,.word "acc",.comma,.word "element",.rp] t | none
  if let some u := take [.word "acc",.plus,.word "element",.dot,.word "name"] t then
    return (false,u)
  let ⟨.equal true false,_,_⟩::t ← take [.lc,.word "const",.word "letter",.eq,
    .word "element",.dot,.word "name",.dot,.word "slice",.lp,.decimal 0,.comma,
    .decimal 1,.rp,.semi,.word "const",.word "previousLetter",.eq,.word "acc",.dot,
    .word "slice",.lp,.minus,.decimal 1,.rp,.semi,.word "if",.lp,.word "previousLetter"] t | none
  let t ← take [.word "letter",.rp,.lc] t
  let t ← take [.word "acc",.semi,.rc] (← returning t)
  return (true,← take [.word "acc",.plus,.word "letter",.semi,.rc] (← returning t))

end Read

open KeyedTable.Read (take text)

def parse (t : Tokens) : Option Target := do
  let ⟨.decimal n,_,_⟩::t ← take ([.rb,.semi] ++ Read.same ++
    [.word "array",.dot,.word "length",.comma]) t | none
  let t ← Read.callback (← take [.rp,.semi] t)
  let (compact,t) ← Read.fold t
  let (word,t) ← text (← take ([.comma,.str [],.rp,.semi] ++ Read.same ++
    [.word "reduced",.comma]) t)
  let [] ← take [.rp,.semi] t | none
  return ⟨n,compact,word⟩
end JsProof.Test262.ArrayRatings
