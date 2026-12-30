import Test262SmClassEnvironmentsLex
import Test262SmClassDirectDenied

/-!
One non-global regexp atom in the replace argument position. Both constructor bodies are well formed in strict mode. Keep the entire return expression and both callback identities.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassCallback
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)
open SmClassDirect (blocked classOps Continuation)
open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

def atom := Lexeme.word "#literal:a"

def piece (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '/', 'a' :: '/' :: xs => some (.symbol atom,xs)
  | _,_ => SmGeneratorSyntax.piece line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩
abbrev lex := SmScanner.lex scheme

structure Program where
  replacer : String
  replacement : Text
  comparator : String
  first : Nat
  second : Nat
  third : Nat
  deriving Lean.ToExpr

def block (t : Tokens) : Option (String × Tokens) := do
  let (f,t) ← cls (← take [.word "function"] t)
  pure (f,← take [.lp,.rp,.lc] t)

def entry (t : Tokens) : Option (String × Tokens) := do
  let (f,t) ← cls (← take [.word "class"] t)
  pure (f,← take [.lc,.word "constructor",.lp] t)

def close (t : Tokens) : Option Tokens := do
  let t ← take [.rc,.rc] t
  throws "TypeError" ((take [.semi] t).getD t)

def parse (t : Tokens) : Option Program := do
  let (f,t) ← block t
  let (map,t) ← cls (← take [.word "var"] t)
  let (v,t) ← textToken (← take [.eq,.lc,.word "a",.colon] t)
  let (r,t) ← entry (← take [.rc,.semi] t)
  let (index,t) ← cls t
  guard (map ≠ r ∧ map ≠ index)
  let t ← tight (← take [.rp,.lc,.word "return"] t)
  let t ← take [.word map,.lb,.word index,.rb] t
  let t ← close ((take [.semi] t).getD t)
  let ([97],t) ← textToken t | none
  let t ← take [.dot,.word "replace",.lp,atom,.comma,.word r,.rp,.rp,.semi,.rc] t
  let (g,t) ← block t
  guard (f ≠ g)
  let (s,t) ← entry t
  let (x,t) ← cls t
  let (y,t) ← cls (← take [.comma] t)
  guard (x ≠ y)
  let t ← tight (← take [.rp,.lc,.word "return"] t)
  let t ← close (← take [.word x,.minus,.word y,.semi] t)
  let (a,t) ← number (← take [.lb] t)
  let (b,t) ← number (← take [.comma] t)
  let (c,t) ← number (← take [.comma] t)
  let [] ← take [.rb,.dot,.word "sort",.lp,.word s,.rp,.rp,.semi,.rc,
    .word f,.lp,.rp,.semi,.word g,.lp,.rp,.semi] t | none
  pure ⟨r,v,s,a,b,c⟩

def Program.items (p : Program) := [num p.first,num p.second,num p.third]

end JsProof.Test262.SmClassCallback
