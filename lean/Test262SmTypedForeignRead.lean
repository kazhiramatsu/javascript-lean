import Test262SmTypedClone

/-!
Read the outer Script and separately consume all of the two inner sources.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedForeign
open Objects
open Values (Text Number Datum)
open GeneratorMeta (V key str flag num unpack repack guarded ascii)
open TypedArrays (Witness Element)
open TypedArrays.Species (big)
open TypedArrays.Construction (Initialized)
open TypedArrays.Copy (Path geometry target)
open TypedArrays.Transfer (Copied lane)
open TypedCtorCopy (destination readAt Converted)
open TypedArrayIndex (Filled region converted exactCell Snapshot)
open TypedArrayResize (format)
open ByteConversions (atIndex)
open DataViews (Bytes)
open SmTypedShell (Ctor roster Group)
open FunctionNew (Store deny)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open SmSuperSpread (number)


open SmGeneratorSyntax (rescan Recovered recovered)
open SmTypedClone (assertProto assertBuffer bodyError nativeLoop)

inductive Kind where
  | direct | shared
  deriving DecidableEq, Lean.ToExpr

abbrev lex := SmGeneratorSyntax.lex
abbrev piece := SmGeneratorSyntax.piece
abbrev scheme := SmGeneratorSyntax.scheme

def Kind.expression : Kind → List Lexeme
  | .direct => [.word "new",.word "Int32Array",.lp,.number 0,.rp]
  | .shared => [.word "new",.word "Int32Array",.lp,.word "new",.word "SharedArrayBuffer",
      .lp,.number 0,.rp,.rp]

def accepts (k : Kind) (s : Text) : Bool :=
  match rescan s with
  | none => false
  | some ts => decide (take k.expression ts = some [])

structure Program where
  standard : Text
  shared : Text
  message : Text
  deriving Lean.ToExpr

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "const",.word "thisGlobal",.eq,.word "this",.semi,
    .word "const",.word "otherGlobal",.eq,.word "$262",.dot,.word "createRealm",.lp,
    .rp,.dot,.word "global",.semi,.word "const",.word "typedArrays",.eq,.lb,
    .word "otherGlobal",.dot,.word "eval",.lp] ts
  let (ordinary,t) ← textToken t
  let t ← take [.rp,.rb,.semi,.word "if",.lp,.word "this",.dot,.word "SharedArrayBuffer",
    .rp,.lc,.word "typedArrays",.dot,.word "push",.lp,.word "otherGlobal",.dot,.word "eval",.lp] t
  let (shared,t) ← textToken t
  let t ← take [.rp,.rp,.semi,.rc,.word "for",.lp,.word "let",.word "typedArray",
    .word "of",.word "typedArrays",.rp,.lc,.word "Object",.dot,.word "defineProperty",
    .lp,.word "typedArray",.dot,.word "buffer",.comma,.str (ascii "constructor"),.comma,
    .lc,.word "get"] t
  let (msg,t) ← bodyError t
  let t ← nativeLoop "ctor" (← take [.rc,.rp,.semi] t)
  let t ← take [.word "let",.word "newTypedArray",.eq,.word "new",.word "ctor",
    .lp,.word "typedArray",.rp,.semi] t
  let t ← assertProto "newTypedArray" true (← assertProto "newTypedArray" false t)
  let [] ← take [.rc,.rc] (← assertBuffer "newTypedArray" t) | none
  pure ⟨ordinary,shared,msg⟩

def approved (p : Program) := accepts .direct p.standard && accepts .shared p.shared

end JsProof.Test262.SmTypedForeign
