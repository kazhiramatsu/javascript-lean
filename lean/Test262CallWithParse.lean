import Test262CallWithRead

/-!
Only the `in` operation converts the function itself to a property key. A separate reader handles the two writes to the same hoisted global binding and the call within a third object environment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallWith
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken numberToken)
open FunctionNew.Read (Reader L dot guardEnd rejectIf failure)
open FunctionAlias.Read (textCheck numberCheck)
open GeneratorMeta (ascii unpack)
open ForInGuard (ne)
open Values (Text)


namespace Read

def own (x : String) : L :=
  dot x "hasOwnProperty" ++ [.lp,.str (ascii "__func"),.rp]

def membership : Reader Program := fun ts => do
  let (x,ts) ← a ts
  let (y,ts) ← base (← take [.semi] ts)
  let ts ← bindClosure "a" (← take withObject ts)
  let ts ← rejectIf (own "__obj") [] (← take [.rc] ts)
  let ts ← rejectIf ([.bang,.lp] ++ own "this" ++ [.rp]) [] ts
  let ts ← rejectIf [.word "__func",.word "in",.word "__obj"] [] ts
  let ts ← rejectIf (dot "this" "__func" ++ [.same,.word "undefined"]) [] ts
  pure (.membership x y,ts)

def twice : Reader Program := fun ts => do
  let (k,ts) ← textCheck [.word "typeof",.word "__func"] ts
  let (x,ts) ← a ts
  let (b,ts) ← textToken (← take [.comma,.word "b",.eq] ts)
  let (y,ts) ← base (← take [.semi] ts)
  let ts ← bindClosure "a" (← take (withObject ++ [.word "while",.lp,.number 1,.rp,.lc]) ts)
  let (first,ts) ← numberCheck call (← take ([.word "break",.semi,.rc,.rc] ++ dropVar) ts)
  let (z,ts) ← obj ts
  let (w,ts) ← textToken (← take [.comma,.word "b",.colon] ts)
  let ts ← bindClosure "b" (← take ([.rc,.semi] ++ withObject) ts)
  let (second,ts) ← textCheck call (← take (.rc :: dropVar) ts)
  let (u,ts) ← numberToken (← take [.word "with",.lp,.lc,.word "a",.colon] ts)
  let (c,ts) ← textToken (← take [.comma,.word "b",.colon] ts)
  let (last,ts) ← textCheck call (← take [.rc,.rp,.lc] ts)
  pure (.twice ⟨x,b,y,z,w,u,c,k,first,second,last⟩,← take [.rc] ts)

end Read

def grammar (ts : Tokens) :=
  Read.transfer false ts <|> Read.transfer true ts <|> Read.callee false ts <|>
  Read.callee true ts <|> Read.placement false ts <|> Read.placement true ts <|>
  Read.caught false false ts <|> Read.caught false true ts <|> Read.caught true false ts <|>
  Read.replace ts <|> Read.membership ts <|> Read.twice ts

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← grammar ts | none
  pure p

theorem parse_iff {ts p} : parse ts = some p ↔ grammar ts = some (p,[]) := by
  constructor
  · intro ok
    obtain ⟨⟨q,t⟩,hit,ok⟩ := unpack ok
    cases t with
    | nil => cases ok; exact hit
    | cons => cases ok
  · intro hit
    exact GeneratorMeta.repack hit rfl

end JsProof.Test262.CallWith
