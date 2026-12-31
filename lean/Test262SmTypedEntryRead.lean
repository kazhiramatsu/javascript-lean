import Test262SmTypedEntryLoop

/-!
Read a nonempty array of primitive expressions, or the dedicated 1n BigInt token in its bracket-delimited position. Require the same lexical binding, the restricted production after return and the exact two iterator entry paths.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedEntry
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)
open TypedArrayStates (Layout callbackId)
open TypedArrays (Element)
open SmTypedLoop (Visits)
open Objects.Iteration
open TryCatch (World)

open SmTypedShell (Ctor Group roster)
open TypedArrays.ObjectInput (Constructs evaluate)
open TypedArrays.Static (End)


def piece (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '1','n'::']'::tail => some (.symbol (.word "#1n"),']'::tail)
  | _,_ => SmGeneratorSyntax.piece line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩
abbrev lex := SmScanner.lex scheme

inductive Program where
  | plain (primitives : List Atom)
  | big
  deriving Lean.ToExpr

def atom : Tokens → Option (Atom × Tokens)
  | ⟨.number n,_⟩::t => some (.plain (.number (.ofNat n)),t)
  | ⟨.str s,_⟩::t => some (.plain (.text s),t)
  | ⟨.word "true",_⟩::t => some (.plain (.flag true),t)
  | ⟨.word "false",_⟩::t => some (.plain (.flag false),t)
  | ⟨.word "null",_⟩::t => some (.plain .null,t)
  | ⟨.word "undefined",_⟩::t => some (.plain .undef,t)
  | ⟨.word "Symbol",_⟩::⟨.dot,_⟩::⟨.word "iterator",_⟩::t => some (.iterator,t)
  | _ => none

def fields : Nat → Tokens → Option (List Atom × Tokens)
  | 0,_ => none
  | n+1,ts => do
    let (x,t) ← atom ts
    match t with
    | ⟨.rb,_⟩::t => pure ([x],t)
    | ⟨.comma,_⟩::t =>
      let (xs,t) ← fields n t
      pure (x::xs,t)
    | _ => none

def parse : Tokens → Option Program
  | ⟨.word "let",_⟩::ts => do
    let (xs,t) ← fields 12 (← take [.word "primitives",.eq,.lb] ts)
    let t ← take [.semi,.word "for",.lp,.word "let",.word "ctor",.word "of",
      .word "typedArrayConstructors",.rp,.lc] t
    let t ← take [.word "for",.lp,.word "let",.word "primitive",.word "of",
      .word "primitives",.rp,.lc,.word "let",.word "arg",.eq,.lc] t
    let t ← take [.lb,.word "Symbol",.dot,.word "iterator",.rb,.lp,.rp,.lc,.word "return"] t
    let t ← take [.word "primitive",.semi,.rc,.rc,.semi] (← tight t)
    let [] ← take [.lc,.word "new",.word "ctor",.lp,.word "arg",.rp,.semi,.rc,.rp,.semi,
      .rc,.rc] (← throws "TypeError" t) | none
    pure (.plain xs)
  | t => do
    let t ← take [.word "const",.word "testArray",.eq,.lb,.word "#1n",.rb,.semi,
      .word "for",.lp,.word "const",.word "constructor",.word "of",
      .word "anyTypedArrayConstructors",.rp,.lc] t
    let t ← take [.word "new",.word "constructor",.lp,.word "testArray",.rp,.rp,.semi]
      (← throws "TypeError" t)
    let [] ← take [.word "new",.word "constructor",.lp,.word "testArray",.dot,
      .word "values",.lp,.rp,.rp,.rp,.semi,.rc] (← throws "TypeError" t) | none
    pure .big

end JsProof.Test262.SmTypedEntry
