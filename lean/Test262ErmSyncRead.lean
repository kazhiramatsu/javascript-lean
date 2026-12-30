import Test262ErmSyncAbsent

/-!
Read both full source forms. Log binding, symbol key and the ordering of move, use and dispose are part of the grammar.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmSync
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family load gate Reads load_iff)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame Env resolve hooks)
open ErmOrder (Method)
open ErmLocal (runLocal local_trace stack useName)

namespace Decode
open ErmLocal (tokens)
open ErmLocal.Decode (takeName selfCall beginStack namedIife guardedCall nat member use)
open ErmOrder.Decode (push)
open ErmFlow.Decode (comparison)

def beginLog (name : String) :=
  tokens [.word "let",.word name,.eq,.lb,.rb,.semi]

def nilCase (name value : String) (ts : Tokens) : Option (Check × Tokens) := do
  let (_,t) ← takeName (← tokens [.lp,.word "function"] (← beginLog name ts))
  let t ← tokens [.lp,.rp,.lc,.word "using"] t
  let ⟨.word "x",false⟩::t := t | none
  let (n,t) ← push name (← tokens [.eq,.word value,.semi] t)
  let (xs,t) ← comparison name (← selfCall (← tokens [.semi] t))
  pure (⟨n,xs⟩,t)

def nullish (ts : Tokens) : Option Program := do
  let (x,t) ← nilCase "withNullvalues" "null" ts
  let (y,[]) ← nilCase "withUndefinedvalues" "undefined" t | none
  pure (.nullish x y)

def move :=
  tokens [.word "let",.word "newStack",.eq,.word "stack",.dot,.word "move",.lp,.rp,.semi]

def closed (ts : Tokens) : Option Tokens := do
  let (name,t) ← takeName (← tokens [.word "function"] ts)
  let t ← beginStack .sync (← tokens [.lp,.rp,.lc] t)
  let t ← move (← ErmLocal.Decode.dispose t)
  let (_,t) ← guardedCall "throws" "ReferenceError" name (← tokens [.rc,.semi] t)
  pure t

def method (log name : String) (ts : Tokens) : Option (Method × Tokens) := do
  let t ← tokens [.word "const",.word name,.eq,.lc,.word "value",.colon] ts
  let (v,t) ← nat t
  let t ← tokens ([.comma] ++ member .sync ++ [.lp,.rp,.lc]) t
  let (n,t) ← push log t
  pure (⟨v,n⟩,← tokens [.semi,.rc,.rc,.semi] t)

def transferring (t : Tokens) : Option Tokens := do
  move (← use "secondDisposable" (← use "firstDisposable" t))

def transfer (ts : Tokens) : Option Program := do
  let t ← namedIife .sync (← beginLog "valuesNormal" (← closed ts))
  let (a,t) ← method "valuesNormal" "firstDisposable" t
  let (b,t) ← method "valuesNormal" "secondDisposable" t
  let t ← tokens [.word "newStack",.dot,.word "dispose",.lp,.rp,.semi] (← transferring t)
  let (ns,t) ← comparison "valuesNormal" (← selfCall (← ErmLocal.Decode.dispose t))
  let t ← namedIife .sync t
  let (x,t) ← ErmLocal.Decode.literal .sync "firstDisposable" t
  let (y,t) ← ErmLocal.Decode.literal .sync "secondDisposable" t
  let t ← tokens [.word "assert",.dot,.word "notSameValue",.lp,.word "stack",.comma,
    .word "newStack",.rp,.semi] (← transferring t)
  let [] ← selfCall t | none
  pure (.move ⟨a,b⟩ ns ⟨⟨x.value,x.returned⟩,⟨y.value,y.returned⟩⟩)

def start : Tokens → Option Program
  | ts@(⟨.word "let",_⟩::_) => nullish ts
  | ts@(⟨.word "function",_⟩::_) => transfer ts
  | _ => none
end Decode

abbrev parse := Decode.start

end JsProof.Test262.ErmSync
