import Test262TrySwitchReadCase

/-!
The three fixed names are resolved statically. The two uses of each repeated function share its one parsed definition. Only comparison success skips failureMessage, whose entire syntax is still checked. There are no free reads from global result or value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TrySwitch
open JsProof.Test262.Runtime (Tokens)
open TryLoop (Stmt Reader integer literal)
open AsyncFromSync (take start textToken)
open ForInGuard (ne testError)

def lex := TryLoop.lex

def throwLiteral (ts : Tokens) : Option (Stmt × Tokens) := do
  let (v,ts) ← literal (← start "throw" ts)
  pure (.simple (.raise (.literal v)),← take [.semi] ts)

def prelude (ts : Tokens) : Option (Instruction × Tokens) := do
  let (a,ts) ← throwLiteral (← take [.word "try",.lc] ts)
  let (b,ts) ← throwLiteral ts
  let ts ← testError [] ts
  let ts ← take [.rc,.word "catch",.lp,.word "e",.rp,.lc] ts
  let (x,ts) ← literal (← take [.word "if",.lp,.word "e",.same] ts)
  let ts ← testError [] (← take [.rp,.lc] ts)
  let (y,ts) ← literal (← take [.rc,.word "if",.lp,.word "e",ne] ts)
  let ts ← testError [.plus,.word "e"] (← take [.rp,.lc] ts)
  let k := TryLoop.Ref.localName .e
  let body := Stmt.sequence a (.sequence b (.simple .fail))
  let h := Stmt.sequence (.branch k .strictEqual x (.simple .fail))
    (.branch k .strictUnequal y (.simple (.message k)))
  pure (.plain (.protect body (.clause (some .e)) h false (.simple .empty)),← take [.rc,.rc] ts)

def failureMessage (ts : Tokens) : Option Tokens := do
  let ts ← start "throw" ts
  let (_,ts) ← textToken (← take [.word "new",.word "Test262Error",.lp] ts)
  if let some tail := take [.plus,.word "SwitchTest1",.lp] ts then
    let (_,tail) ← integer tail
    take [.rp,.rp,.semi] tail
  else take [.rp,.semi] ts

def assertion (name : String) (f : Function) (ts : Tokens) :
    Option (Instruction × Tokens) := do
  let (v,ts) ← integer (← take [.word "if",.lp,.word name,.lp] ts)
  let (n,ts) ← integer (← take [.rp,ne] ts)
  pure (.expect f v n,← failureMessage (← take [.rp] ts))

def flagTest (ts : Tokens) : Option (Instruction × Tokens) := do
  let ts ← take [.word "if",.lp,.word "c2"] ts
  let (op,ts) ← if let some tail := take [.same] ts then
      pure (TryLoop.Comparison.strictEqual,tail)
    else do
      pure (.strictUnequal,← take [ne] ts)
  let (n,ts) ← integer ts
  let test := Stmt.branch (.global flag) op (.integer n) (.simple .fail)
  pure (.plain test,← testError [] (← take [.rp] ts))

def wrapped (f : Function) (ts : Tokens) : Option (Instruction × Tokens) := do
  let (v,ts) ← integer (← take [.word "try",.lc,.word "var",.word "x3",.eq,
    .word "SwitchTest3",.lp] ts)
  let (n,ts) ← integer (← take [.rp,.semi,.word "if",.lp,.word "x3",ne] ts)
  let ts ← testError [.plus,.word "x3"] (← take [.rp] ts)
  let ts ← testError [] (← take [.rc,.word "catch",.lp,.word "e",.rp,.lc] ts)
  pure (.wrapped f v n,← take [.rc] ts)

def extension (ts : Tokens) : Option Program := do
  let (c,ts) ← integer (← take [.word "var",.word "c2",.eq] ts)
  let (f,ts) ← function "SwitchTest2" false (← take [.semi] ts)
  let (a,ts) ← assertion "SwitchTest2" f ts
  let (b,ts) ← flagTest ts
  let (d,ts) ← assertion "SwitchTest2" f ts
  let (e,ts) ← flagTest ts
  let (g,ts) ← function "SwitchTest3" false ts
  let (last,[]) ← wrapped g ts | none
  pure [.plain (.simple (.declare flag c)),a,b,d,e,last]

def parse (ts : Tokens) : Option Program := do
  let (before,ts) ← if let some (a,t) := prelude ts then pure ([a],t) else pure ([],ts)
  let (f,ts) ← function "SwitchTest1" true ts
  let (a,ts) ← assertion "SwitchTest1" f ts
  let (b,ts) ← assertion "SwitchTest1" f ts
  let after ← if ts.isEmpty then pure [] else extension ts
  pure (before ++ (a::b::after))

end JsProof.Test262.TrySwitch
