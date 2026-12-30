import Test262ErmCombinedRun

/-!
Nine ordered clients. Respect no-LineTerminator restrictions in every using declaration, postfix increment and yield expression.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmCombined
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family load gate Reads load_iff)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame Env resolve hooks)
open ErmOrder (Method)
open ErmLocal (runLocal local_trace stack useName)

open ErmFlow (acquire Registered registered)
open ResourceEffect (callback ref)
open UsingRun (Ticket)
open ErmLoop (Header Atom)
open ErmSync (log compare)


namespace Decode
open ErmLocal (tokens)
open ErmLocal.Decode (message takeName selfCall)
open ErmSync.Decode (beginLog)
open ErmOrder.Decode (push)
open ErmAbrupt.Decode (binding header)
open ErmFlow.Decode (comparison)

def iife (ts : Tokens) : Option Tokens := do
  let (_,t) ← takeName (← tokens [.lp,.word "function"] ts)
  tokens [.lp,.rp,.lc] t

def item (log : String) (name := "x") := ErmFlow.Decode.literal log name .sync .sync

def block (ts : Tokens) : Option (Adjacent × Tokens) := do
  let name := "blockValues"
  let t ← iife (← beginLog name ts)
  let (resource,t) ← item name "x" (← tokens [.lc] t)
  let (v,t) ← push name t
  let (xs,t) ← comparison name (← selfCall (← tokens [.semi,.rc] t))
  pure (⟨resource,v,xs⟩,t)

def iteration (name : String) (ts : Tokens) : Option Tokens := do
  let ⟨.word "using",_⟩::⟨.word "x",false⟩::t := ts | none
  let t ← tokens [.eq,.lc,.word "value",.colon,.word "i",.comma] t
  let t ← header .sync t
  tokens [.word name,.dot,.word "push",.lp,.word "this",.dot,.word "value",.rp,
    .semi,.rc,.rc,.semi,.rc] t

def cycle (name : String) (ts : Tokens) : Option (ErmLoop.Program × Tokens) := do
  let (k,t) ← ErmLoop.Decode.clause name (← iife (← beginLog name ts))
  let (v,t) ← ErmLoop.Decode.atom (← tokens [.word name,.dot,.word "push",.lp] (← iteration name t))
  let t ← selfCall (← tokens [.rp,.semi] t)
  let t ← tokens [.word "assert",.dot,.word "compareArray",.lp,.word name,.comma,.lb] t
  let (xs,t) ← ErmLoop.Decode.expected 5 t
  pure (⟨k,v,xs⟩,← tokens [.rp,.semi] t)

def body (ts : Tokens) : Option (Pair × Tokens) := do
  let name := "functionBodyValues"
  let (a,t) ← item name "x" (← iife (← beginLog name ts))
  let (b,t) ← item name "y" t
  let (xs,t) ← comparison name (← selfCall t)
  pure (⟨a,b,xs⟩,t)

def request := tokens [.word "iter",.dot,.word "next",.lp,.rp,.semi]

def generator (ts : Tokens) : Option (Adjacent × Tokens) := do
  let name := "generatorBodyValues"
  let t ← tokens [.word "function",.star,.word "gen",.lp,.rp,.lc] (← beginLog name ts)
  let (m,t) ← item name "x" t
  let ⟨.word "yield",_⟩::⟨.word "x",false⟩::t := t | none
  let t ← iife (← tokens [.semi,.rc] t)
  let t ← tokens [.word "let",.word "iter",.eq,.word "gen",.lp,.rp,.semi] t
  let (v,t) ← push name (← request (← request t))
  let (xs,t) ← comparison name (← selfCall (← tokens [.semi] t))
  pure (⟨m,v,xs⟩,t)

def construct (name : String) (ts : Tokens) : Option Tokens := do
  let t ← tokens [.word "let",.word "example",.eq,.word "new",.word name,.lp,.rp,.semi] (← iife ts)
  selfCall t

def staticBlock (ts : Tokens) : Option (Static × Tokens) := do
  let name := "classStaticBlockBodyValues"
  let t ← tokens [.word "class",.word "staticBlockClass",.lc,.word "static",.lc] (← beginLog name ts)
  let (m,t) ← item name "x" t
  let (xs,t) ← comparison name (← construct "staticBlockClass" (← tokens [.rc,.rc] t))
  pure (⟨m,xs⟩,t)

def constructorHead : List Lexeme := [.lc,.word "constructor",.lp,.rp,.lc]

def derived (ts : Tokens) : Option (Adjacent × Tokens) := do
  let name := "derivedConstructorValues"
  let t ← tokens ([.word "class",.word "baseClass"] ++ constructorHead) (← beginLog name ts)
  let (v,t) ← push name t
  let t ← tokens ([.semi,.rc,.rc,.word "class",.word "subClass",.word "extends",.word "baseClass"] ++
    constructorHead ++ [.word "try",.lc]) t
  let (m,t) ← item name "x" t
  let t ← tokens [.rc,.word "catch",.lp,.word "e",.rp,.lc,.word "return",.semi,.rc,
    .word "finally",.lc,.word "super",.lp,.rp,.semi,.rc,.rc,.rc] t
  let (xs,t) ← comparison name (← construct "subClass" t)
  pure (⟨m,v,xs⟩,t)

def without (ts : Tokens) : Option Without := do
  let (n,t) ← takeName (← tokens [.word "function"] (← beginLog "values" ts))
  let (v,t) ← binding .sync "x" (← tokens [.lp,.rp,.lc,.lc] t)
  let (w,t) ← push "values" (← tokens [.rc,.semi] t)
  let t ← tokens [.semi,.rc,.rc,.word "assert",.dot,.word "throws",.lp,.word "TypeError",
    .comma,.word n,.comma] t
  let (_,t) ← message t
  let [] ← tokens [.rp,.semi] t | none
  pure ⟨v,w⟩

def program (ts : Tokens) : Option Program := do
  let (a,t) ← block ts
  let (b,t) ← cycle "forStatementValues" t
  let (c,t) ← cycle "forInStatementValues" t
  let (d,t) ← cycle "forOfStatementValues" t
  let (e,t) ← body t
  let (f,t) ← generator t
  let (g,t) ← staticBlock t
  let (h,t) ← derived t
  pure ⟨a,b,c,d,e,f,g,h,← without t⟩

end Decode
abbrev parse := Decode.program

end JsProof.Test262.ErmCombined
