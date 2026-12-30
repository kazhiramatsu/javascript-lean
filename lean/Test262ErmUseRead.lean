import Test262ErmUseRun

/-!
A fixed Script shape with independent log payloads, comparison lists, method values, thrown strings, captured error names and declaration/call pairs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmUse
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family load gate Reads load_iff)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame Env resolve hooks)
open ErmOrder (Method)
open ErmLocal (runLocal local_trace stack useName)

open ErmSync (log compare)
open ErmLocal (HookData)

namespace Decode
open ErmLocal (tokens)
open ErmLocal.Decode (selfCall namedIife guardedCall nat member use dispose hookData word)
open ErmAdopt.Decode (declaration call assertion)
open ErmOrder.Decode (push)
open ErmFlow.Decode (comparison)
open ErmSync.Decode (beginLog method)

def around (name input : String) (ts : Tokens) : Option (Around × Tokens) := do
  let t ← namedIife .sync (← beginLog name ts)
  let (x,t) ← push name t
  let (y,t) ← push name (← use input (← tokens [.semi] t))
  let (ns,t) ← comparison name (← selfCall (← tokens [.semi] t))
  pure (⟨x,y,ns⟩,t)

def logged (name : String) (twice : Bool) (ts : Tokens) : Option (Logged × Tokens) := do
  let t ← namedIife .sync (← beginLog name ts)
  let (m,t) ← method name "disposable" t
  let t ← dispose (← use "disposable" t)
  let t ← if twice then dispose t else pure t
  let (ns,t) ← comparison name (← selfCall t)
  pure (⟨m,ns⟩,t)

def primitive (ts : Tokens) : Option (String × Nat × Tokens) := do
  let (name,t) ← declaration ts
  let (n,t) ← nat (← call "use" t)
  pure (name,n,← assertion "TypeError" name t)

def invalid (ts : Tokens) : Option (String × Invalid × Tokens) := do
  let (name,t) ← declaration ts
  let (v,t) ← nat (← tokens [.word "const",.word "disposable",.eq,.lc,.word "value",.colon] t)
  let (m,t) ← hookData (← tokens ([.comma] ++ member .sync ++ [.colon]) t)
  let t ← use "disposable" (← tokens [.comma,.rc,.semi] t)
  let (_,t) ← guardedCall "throws" "TypeError" name (← tokens [.rc,.semi] t)
  pure (name,⟨v,m⟩,t)

def missing (ts : Tokens) : Option (String × String × Tokens) := do
  let (name,t) ← declaration ts
  let (x,t) ← word (← call "use" (← dispose t))
  guard (x = "disposable")
  pure (name,x,← assertion "ReferenceError" name t)

def program (ts : Tokens) : Option Program := do
  let (a,t) ← around "valuesWithNull" "null" ts
  let (b,t) ← around "valuesWithUndefined" "undefined" t
  let (c,v,t) ← primitive t
  let (x,t) ← logged "valuesNormal" false t
  let (d,p,t) ← invalid t
  let (e,q,t) ← invalid t
  let (f,r,t) ← invalid t
  let (y,t) ← logged "valuesWithTwiceDisposal" true t
  let (i,arg,t) ← missing t
  let (j,one,t) ← ErmExceptions.Decode.fresh true t
  let (k,pair,[]) ← ErmExceptions.Decode.pair .stack t | none
  let names := ["valuesWithNull","valuesWithUndefined",c,"valuesNormal",d,e,f,
    "valuesWithTwiceDisposal",i,j,"firstDisposeError","secondDisposeError",k,"Run" ++ k]
  pure ⟨names,a,b,v,x,p,q,r,y,arg,one,pair⟩

end Decode
abbrev parse := Decode.program

end JsProof.Test262.ErmUse
