import Test262FunctionComputeRead

/-!
Full-token validation for function declarations and calls, including branches not entered on success. In the paired object probes the legacy diagnostics refer to the first function. Neither changes the actual guard target.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionCompute
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken numberToken)
open FunctionNew.Read (Reader L dot guardEnd rejectIf failure)
open FunctionAlias.Read (textCheck numberCheck)
open GeneratorMeta (ascii unpack)
open ForInGuard (ne)
open Recursive (Form)

namespace Read

def begin (name : String) (args : L) :=
  take ([.word "function"] ++ call name args ++ [.lc])

def close := take [.semi,.rc,.semi]

def literal : Reader Program := fun ts => do
  let (s,ts) ← textToken (← ret (← begin "__func" [] ts))
  let (kind,ts) ← kind "__func" (← close ts)
  let (expected,ts) ← textCheck (call "__func" []) ts
  pure (.literal s kind expected,ts)

def prefixInc : Reader Program := fun ts => do
  let ts ← take [.increment,.word "arg"] (← ret (← begin "__func" [.word "arg"] ts))
  let (k,ts) ← kind "__func" (← close ts)
  let (x,ts) ← numberToken (← take [.word "if",.lp,.word "__func",.lp] ts)
  let (y,ts) ← numberToken (← take [.rp,ne] ts)
  pure (.increment x y k,← guardEnd (.plus :: call "__func" [.number x]) ts)

def nested : Reader Program := fun ts => do
  let params : L := [.word "arg1",.comma,.word "arg2",.comma,.word "arg3"]
  let ts ← take [.word "arg1",.addEq,.lp,.word "arg2",.addEq,.word "arg3",.rp]
    (← ret (← begin "__func" params ts))
  let (k,ts) ← kind "__func" (← close ts)
  let (x,ts) ← numberToken (← take [.word "if",.lp,.word "__func",.lp] ts)
  let (y,ts) ← numberToken (← take [.comma] ts)
  let (z,ts) ← numberToken (← take [.comma] ts)
  let (w,ts) ← numberToken (← take [.rp,ne] ts)
  let args : L := [.number x,.comma,.number y,.comma,.number z]
  pure (.nested x y z w k,← guardEnd (.plus :: call "__func" args) ts)

def callback : Reader Program := fun ts => do
  let ts ← take [.word "arg",.plus,.number 1] (← ret (← begin "__func__INC" [.word "arg"] ts))
  let params : L := [.word "incrementator",.comma,.word "arg",.comma,.word "mult"]
  let ts ← take (call "incrementator" [.word "arg"] ++ [.star,.word "mult"])
    (← ret (← begin "__func__MULT" params (← close ts)))
  let (x,ts) ← numberToken (← take [.word "if",.lp,.word "__func__MULT",.lp,
    .word "__func__INC",.comma] (← close ts))
  let (m,ts) ← numberToken (← take [.comma] ts)
  let (n,ts) ← numberToken (← take [.rp,ne] ts)
  pure (.callback x m n,← guardEnd [] ts)

/-- Both failure messages in the second probe refer to the first
function. The conditions must still name the second function. -/
def field (formal : Bool) : Reader Fields.Input := fun ts => do
  let name := if formal then "func__" else "__func"
  let ref : L := if formal then [.word "arg"] else arg 0
  let ts ← begin name (if formal then [.word "arg"] else []) ts
  let (sep,ts) ← textToken (← take (ref ++ [.dot,.word "name",.plus]) (← ret ts))
  let ts ← take ([.plus] ++ ref ++ [.dot,.word "surname"]) ts
  let (k,ts) ← textToken (← take [.word "if",.lp,.word "typeof",.word name,ne] (← close ts))
  let ts ← guardEnd [.plus,.word "typeof",.word "__func"] ts
  let (a,ts) ← textToken (← take [.word "if",.lp,.word name,.lp,.lc,.word "name",.colon] ts)
  let (b,ts) ← textToken (← take [.comma,.word "surname",.colon] ts)
  let (expected,ts) ← textToken (← take [.rc,.rp,ne] ts)
  let args : L := [.lc,.word "name",.colon,.str a,.comma,.word "surname",.colon,.str b,.rc]
  pure (⟨a,sep,b,expected,k⟩,← guardEnd (.plus :: call "__func" args) ts)

def pair : Reader Program := fun ts => do
  let (first,ts) ← field false ts
  let (second,ts) ← field true ts
  pure (.fields first second,ts)

end Read

def grammar (ts : Tokens) :=
  Read.recursive ts <|> Read.inlineRec ts <|> Read.identity false ts <|> Read.identity true ts <|>
    Read.join ts <|> Read.literal ts <|> Read.prefixInc ts <|> Read.nested ts <|> Read.pair ts <|>
    Read.callback ts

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

end JsProof.Test262.FunctionCompute
