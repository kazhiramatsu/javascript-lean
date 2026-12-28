import Test262TryFunctionReadBody
import Test262TryFunctionCheck

/-!
Each complete declaration has a single matching call site. Outer handlers are read independently of inner handlers. An explicit post-call failure sentinel marks a required escaping exception. An empty catch cannot mask a failed successful-value expectation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryFunction
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take)
open TryLoop (Reader)

def initialization (id : Nat) (ts : Tokens) :=
  take [.word "var",.word (xname id),.eq,.word (fnName id),.lp,.rp,.semi] ts

def outer (id : Nat) : Reader TryLoop.Stmt := fun ts => do
  if let some (a,tail) := write id ts then pure (.simple a,tail)
  else guards id 6 ts

def caller (id : Nat) : Reader Caller := fun ts => do
  if let some tail := take [.word "try",.lc] ts then
    let ts ← initialization id tail
    let (required,inside,ts) ← if let some tail := ForInGuard.testError [] ts then
        pure (true,TryLoop.Stmt.simple .fail,tail)
      else do
        let (inside,tail) ← guards id 6 ts
        pure (false,inside,tail)
    let (name,ts) ← TryLoop.name (← take [.rc,.word "catch",.lp] ts)
    let param ← TryLoop.localParameter name
    let (body,ts) ← outer id (← take [.rp,.lc] ts)
    let (after,ts) ← guards id 6 (← take [.rc] ts)
    pure (⟨some param,required,inside,body,after⟩,ts)
  else
    let (after,ts) ← guards id 6 (← initialization id ts)
    pure (⟨none,false,empty,empty,after⟩,ts)

def row (id : Nat) : Reader Row := fun ts => do
  let counter := take [.word "var",.word (cname id),.eq,.number 0,.semi] ts
  let (body,ts) ← definition id (counter.getD ts)
  let (use,ts) ← caller id ts
  pure (⟨id,counter.isSome,body,use⟩,ts)

def more : Nat → Nat → Tokens → Option (List Row)
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,id,ts => do
    let (r,ts) ← row id ts
    pure (r :: (← more fuel (id+1) ts))

def parse (ts : Tokens) : Option Program := do
  let (first,ts) ← row 1 ts
  pure ⟨first,← more 7 2 ts⟩

end JsProof.Test262.TryFunction
