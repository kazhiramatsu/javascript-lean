import Test262SmGeneratorSyntax

/-!
Two nested constructor loops, four distinct default choices, two throwing setups and both ways of choosing a result constructor. Preserve every length, start index and expected length.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedSpecies
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open Values (Text)

abbrev piece := SmGeneratorSyntax.piece
def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩
abbrev lex := SmScanner.lex scheme

structure Slice where
  count : Nat
  start : Nat
  expected : Nat
  deriving Lean.ToExpr

structure Fault where
  message : Text
  start : Nat
  deriving Lean.ToExpr

structure Program where
  fallback : Slice
  invalid : Fault
  math : Slice
  empty : Slice
  nullish : Slice
  direct : Slice
  wrapped : Slice
  wrong : Fault
  deriving Lean.ToExpr

def constructor (x : String) (value : List Lexeme) (ts : Tokens) : Option Tokens :=
  take ([.word x,.dot,.word "constructor",.eq] ++ value ++ [.semi]) ts

def box (v : Lexeme) : List Lexeme :=
  [.lc,.lb,.word "Symbol",.dot,.word "species",.rb,.colon,v,.rc]

def positive (x : String) (value : List Lexeme) (name : String)
    (ts : Tokens) : Option (Slice × Tokens) := do
  let t ← take [.word "var",.word x,.eq,.word "new",.word "constructor",.lp] ts
  let (n,t) ← numberToken t
  let t ← constructor x value (← take [.rp,.semi] t)
  let (i,t) ← numberToken (← take [.word "assert",.dot,.word "deepEqual",.lp,
    .word x,.dot,.word "slice",.lp] t)
  let (k,t) ← numberToken (← take [.rp,.comma,.word "new",.word name,.lp] t)
  pure (⟨n,i,k⟩,← take [.rp,.rp,.semi] t)

def negative (x : String) (holder : Bool) (ts : Tokens) : Option (Fault × Tokens) := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.lp,.rp] ts
  let t ← take [.arrow,.lc,.word "var",.word x,.eq,.word "new",.word "constructor",.semi,
    .word x,.dot,.word "constructor",.eq] (← tight t)
  let t ← if holder then take [.lc,.lb,.word "Symbol",.dot,.word "species",.rb,.colon] t
    else some t
  let (v,t) ← textToken t
  let t ← if holder then take [.rc] t else some t
  let (i,t) ← numberToken (← take [.semi,.word x,.dot,.word "slice",.lp] t)
  let t ← take [.rp,.semi,.rc] t
  let t ← if holder then some t else do
    let (_,t) ← textToken (← take [.comma] t)
    pure t
  pure (⟨v,i⟩,← take [.rp,.semi] t)

def loop (name : String) := take [.word "for",.lp,.word "var",.word name,
  .word "of",.word "typedArrayConstructors",.rp,.lc]

def parse (ts : Tokens) : Option Program := do
  let t ← loop "constructor" ts
  let (a,t) ← positive "undefConstructor" [.word "undefined"] "constructor" t
  let (b,t) ← negative "strConstructor" false t
  let (c,t) ← positive "mathConstructor" [.word "Math",.dot,.word "sin"] "constructor" t
  let (d,t) ← positive "undefSpecies" (box (.word "undefined")) "constructor" t
  let (e,t) ← positive "nullSpecies" (box (.word "null")) "constructor" t
  let (f,t) ← positive "modifiedConstructor" [.word "constructor2"] "constructor2"
    (← loop "constructor2" t)
  let (g,t) ← positive "modifiedSpecies" (box (.word "constructor2")) "constructor2" t
  let (h,t) ← negative "strSpecies" true (← take [.rc] t)
  let [] ← take [.rc] t | none
  pure ⟨a,b,c,d,e,f,g,h⟩

end JsProof.Test262.SmTypedSpecies
