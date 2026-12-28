import Test262WithEvalLiteral

/-!
Check the exact observation shapes in the original Script, including the conditional diagnostic branches and error handlers. Each expected literal and comparison direction survives parsing.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WithEval
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken numberToken)
open ForInGuard (testError ne)

def Probe.expression : Probe → List Lexeme
  | .binding => [.word "x"]
  | .deleted => [.word "myObj",.dot,.word "del"]
  | .direct => [.word "myObj",.dot,.word "p1"]
  | .nested (.field x) => [.word "myObj",.dot,.word "p1",.dot,.word x]
  | .nested .element => [.word "myObj",.dot,.word "p1",.lb,.number 2,.rb]
  | .nested .invoke => [.word "myObj",.dot,.word "p1",.lp,.rp]

def failure (path : Probe) (ts : Tokens) : Option Tokens :=
  let extra := Lexeme.plus::path.expression
  testError [] ts <|> testError extra ts <|>
    match path with
    | .deleted => testError (extra ++ extra) ts
    | .nested .invoke => testError (.plus::Probe.direct.expression) ts
    | _ => none

def verification (path : Probe) (same : Bool) (ts : Tokens) : Option (Check × Tokens) := do
  let test := if same then ne else Lexeme.same
  let (expected,ts) ← atom (← take ([.word "if",.lp] ++ path.expression ++ [test]) ts)
  let ts ← failure path (← take [.rp,.lc] ts)
  pure (⟨path,same,expected⟩,← take [.rc] ts)

def writeChecks (old new : Item) (ts : Tokens) : Option (List Check) := do
  let (first,t) ← match old,new with
    | .atom _,.atom _ => do
      let (a,t) ← verification .direct true ts
      pure ([a],t)
    | .record "a" _,.record "b" _ => do
      let (a,t) ← verification (.nested (.field "a")) false ts
      let (b,u) ← verification (.nested (.field "b")) true t
      pure ([a,b],u)
    | .triple ..,.triple .. => do
      let (a,t) ← verification (.nested .element) true ts
      pure ([a],t)
    | .constant _,.constant _ => do
      let (a,t) ← verification (.nested .invoke) true ts
      pure ([a],t)
    | _,_ => none
  let (last,[]) ← verification .direct false t | none
  pure (first ++ [last])

def caught (a : Access) (ts : Tokens) : Option (Option Recovery × Check × Tokens) := do
  let (q,t) ← verification (.nested a) false (← take [.word "try",.lc] ts)
  let (v,t) ← numberToken (← take [.rc,.word "catch",.lp,.word "e",.rp,.lc,
    .word "var",.word "x",.eq] t)
  let (c,u) ← verification .binding true (← take [.rc,.semi] t)
  pure (some ⟨a,q.expected,v⟩,c,u)

def removeStart (ts : Tokens) : Item → Option (Option Recovery × Check × Tokens)
  | .atom _ => do
    let (c,t) ← verification .direct false ts
    pure (none,c,t)
  | .record "a" _ => caught (.field "a") ts
  | .triple .. => caught .element ts
  | .constant _ => caught .invoke ts
  | _ => none

def parse (ts : Tokens) : Option Program := do
  let (outside,t) ← atom (← take [.word "this",.dot,.word "p1",.eq] ts)
  let (old,op,t) ← initializeObject (← take [.semi] t)
  match op with
  | .set v => do
    let qs ← writeChecks old v t
    pure ⟨outside,old,.set v,none,qs⟩
  | .remove => do
    let (handler,a,t) ← removeStart t old
    let (b,t) ← verification .direct true t
    let (c,t) ← verification .deleted true t
    let (d,[]) ← verification .direct false t | none
    pure ⟨outside,old,.remove,handler,[a,b,c,d]⟩

end JsProof.Test262.WithEval
