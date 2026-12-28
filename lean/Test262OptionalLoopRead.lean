import Test262OptionalLoopSimple

/-!
The four for statements form a single Script. The accessor and
postfix operators are checked before accepting the client, including
the restricted production after return.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OptionalLoop
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight)
open GeneratorMeta (ascii)
open AsyncFromSync (numberToken start)
open Optional (link)

def comparison (id : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let ts ← take [.word id,.comma] (← sameValue ts)
  let (n,ts) ← numberToken ts
  pure (n,← take [.rp,.semi] ts)

def untilPositive (block : Bool) (ts : Tokens) : Option Tokens := do
  let ts ← take [.rp,.lc,.word "if",.lp,.word "count",.word ">",.number 0,.rp] ts
  let ts ← take (if block then [.lc] else []) ts
  let ts ← take [.word "break",.semi] ts
  take (if block then [.rc,.rc] else [.rc]) ts

def startLoop := take [.word "for",.lp,.word "count",.eq,.number 0,.semi]

def first (ts : Tokens) : Option (Nat × Tokens) := do
  let ts ← objectA (← take [.word "let",.word "count",.semi] ts)
  let ts ← take (access "obj" ++ [.semi]) (← startLoop ts)
  comparison "count" (← untilPositive false (← bump "count" ts))

def guarded (condition : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let ts ← take [.word "for",.lp] ts
  let ts ← take (access "obj" ++ [.semi] ++ access condition ++ [.semi] ++
    access "obj" ++ [.rp,.lc]) ts
  let ts ← bump "count2" ts
  comparison "count2" (← take [.semi,.rc] ts)

def last (ts : Tokens) : Option (Nat × Nat) := do
  let ts ← take [.word "let",.word "touched",.eq,.number 0,.semi,
    .word "const",.word "obj3",.eq,.lc,.word "get",.word "a",.lp,.rp,.lc] ts
  let ts ← start "return" (← take [.semi] (← bump "count" ts))
  let ts ← take [.word "undefined",.semi,.rc,.rc,.semi] ts
  let ts ← take [.word "true",.semi,.word "obj3",link,.word "a",link,.lb] (← startLoop ts)
  let ts ← untilPositive true (← take [.rb] (← bump "touched" ts))
  let (c,ts) ← comparison "count" ts
  let (n,[]) ← comparison "touched" ts | none
  pure (c,n)

def repeatFor (ts : Tokens) : Option Program := do
  let (a,ts) ← first ts
  let ts ← take [.word "let",.word "count2",.eq,.number 0,.semi,.word "const",
    .word "obj2",.eq,.word "undefined",.semi] ts
  let (b,ts) ← guarded "obj2" ts
  let (c,ts) ← guarded "undefined" ts
  let (d,e) ← last ts
  pure (.repeatFor [a,b,c,d,e])

def parse (ts : Tokens) : Option Program :=
  match ts with
  | ⟨.word "let",_⟩ :: _ =>
    if (take [.word "let",.word "count",.semi] ts).isSome then repeatFor ts else single ts
  | ⟨.word "const",_⟩ :: _ => propertyNames ts
  | _ => failures ts

end JsProof.Test262.OptionalLoop
