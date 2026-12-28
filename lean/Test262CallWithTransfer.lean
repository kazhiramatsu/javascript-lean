import Test262CallWithRun

/-!
Distinct wrappers consume the actual property and name targets, declaration sites, throw and return paths. Every guard retains its own expected operand and each unexecuted message suffix is parsed.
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

abbrev lex := ForInGuard.lex

namespace Read

def ret (ts : Tokens) : Option Tokens := do tight (← take [.word "return"] ts)
def thrown (ts : Tokens) : Option Tokens := do tight (← take [.word "throw"] ts)

def anon : L := [.word "function",.lp,.rp,.lc]
def closure (x : String) (ts : Tokens) : Option Tokens := do
  take [.word x,.semi,.rc] (← ret (← take anon ts))

def constant : Reader Text := fun ts => do
  let (s,ts) ← textToken (← ret (← take anon ts))
  pure (s,← take [.semi,.rc] ts)

def withObject : L := [.word "with",.lp,.word "__obj",.rp,.lc]
def catcher : L := [.word "catch",.lp,.word "e",.rp,.lc]

def transfer (retn : Bool) : Reader Program := fun ts => do
  let target : L := if retn then [.word "p1"] else dot "this" "p1"
  let holder : L := if retn then dot "this" "__obj" else [.word "__obj"]
  let decl : L := if retn then [.word "var"] else []
  let (prior,ts) ← textToken (← take (target ++ [.eq]) ts)
  let (n,ts) ← numberToken (← take ([.semi] ++ holder ++ [.eq,.lc,.word "p1",.colon]) ts)
  let (old,ts) ← constant (← take [.comma,.word "getRight",.colon] ts)
  let (current,ts) ← constant (← take ([.rc,.semi] ++ decl ++ [.word "getRight",.eq]) ts)
  let caller : L := if retn then [.word "resukt",.eq] else [.word "try",.lc]
  let (next,ts) ← textToken (← take ([.semi] ++ caller ++ [.lp] ++ anon ++ withObject ++
    [.word "p1",.eq]) ts)
  let ts ← take ([.semi] ++ decl ++ [.word "getRight",.eq] ++ anon) ts
  let ts ← finish (← take [.word "false",.semi,.rc] (← ret ts))
  let ts ← if retn then ret ts else thrown ts
  let ts ← take [.word "p1",.semi,.rc,.rc,.rp,.lp,.rp,.semi] ts
  let ts ← if retn then pure ts else
    take ([.rc] ++ catcher ++ [.word "resukt",.eq,.word "p1",.semi,.rc]) ts
  let (a,ts) ← textCheck [.word "p1"] ts
  let (b,ts) ← textCheck [.word "getRight",.lp,.rp] ts
  let (c,ts) ← textCheck (dot "__obj" "p1") ts
  let call := dot "__obj" "getRight" ++ [.lp,.rp]
  let ts ← rejectIf (call ++ [ne,.word "false"]) (.plus :: call) ts
  let (r,ts) ← textCheck [.word "resukt"] ts
  pure (.transfer retn ⟨prior,n,old,current,next,a,b,c,r⟩,← take [.word "var",.word "resukt",.semi] ts)

def callee (named : Bool) : Reader Program := fun ts => do
  let lhs : L := if named then dot "this" "callee" else [.word "var",.word "callee"]
  let (x,ts) ← numberToken (← take (lhs ++ [.eq]) ts)
  let ts ← if named then take [.semi,.word "var",.word "b",.semi] ts
    else take [.comma,.word "b",.semi,.word "var"] ts
  let (p,ts) ← textToken (← take [.word "__obj",.eq,.lc,.word "callee",.colon] ts)
  let begin : L := if named then [.word "function",.word "f",.lp,.rp,.lc]
    else [.word "result",.eq,.lp] ++ anon
  let (w,ts) ← numberToken (← take ([.rc,.semi] ++ begin ++
    [.word "with",.lp,.word "arguments",.rp,.lc,.word "callee",.eq]) ts)
  let ts ← take [.semi,.word "b",.eq,.word "true",.semi] ts
  let ts ← if named then do
      take [.word "arguments",.semi,.rc,.rc,.semi,.word "result",.eq,.word "f"] (← ret ts)
    else do
      take [.word "arguments",.semi,.rc,.rp] (← ret (← take [.rc] ts))
  let (a,ts) ← numberCheck [.word "callee"] (← take [.lp,.word "__obj",.rp,.semi] ts)
  let (b,ts) ← textCheck (dot "__obj" "callee") ts
  let (c,ts) ← numberCheck (dot "result" "callee") ts
  let ts ← rejectIf ([.bang,.lp] ++ dot "this" "b" ++ [.rp]) (.plus :: dot "this" "b") ts
  pure (.callee named x p w a b c,ts)

end Read

end JsProof.Test262.CallWith
