import Test262CallArgumentsDelete

/-!
The outer variable and the returned value are parsed independently. The final branch comparing a fresh arguments object with a string consumes that exact string twice. Length guards separately read the source's expected counts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallArguments
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken numberToken)
open FunctionNew.Read (Reader L dot guardEnd rejectIf failure)
open FunctionAlias.Read (textCheck numberCheck)
open GeneratorMeta (ascii unpack)
open ForInGuard (ne)

namespace Read

def formal : Reader Program := fun ts => do
  let ts ← ret [.word "arguments"] (← start [.word "arguments"] ts)
  let (n,ts) ← numberToken (← take [.rc,.semi,.word "if",.lp,.word "__func",.lp] ts)
  let (w,ts) ← numberToken (← take [.rp,ne] ts)
  pure (.formalValue n w,← guardEnd [] ts)

def answer : Reader Values.Text := fun ts => do
  let (s,ts) ← textToken (← take [.word "THE_ANSWER",.eq] ts)
  pure (s,← take [.semi] ts)

def decl : L := [.word "var",.word "arguments",.eq,.word "THE_ANSWER",.semi]

def written (early : Bool) : Reader Program := fun ts => do
  let (s,ts) ← answer ts
  let ts ← start [] ts
  let ts ← if early then do
      take decl (← ret [.word "typeof",.word "arguments"] ts)
    else ret [.word "arguments"] (← take decl ts)
  let (a,ts) ← numberToken (← take [.rc,.semi,.word "if",.lp,.word "__func",.lp] ts)
  let (b,ts) ← numberToken (← take [.comma] ts)
  let (c,ts) ← numberToken (← take [.comma] ts)
  let ts ← take [.rp,ne] ts
  if early then
    let (x,ts) ← textToken ts
    let suffix := call [.number a,.comma,.number b,.comma,.number c]
    pure (.early s a b c x,← guardEnd (.plus :: suffix) ts)
  else pure (.localWrite s a b c,← guardEnd [] (← take [.word "THE_ANSWER"] ts))

def shadow (param : Bool) : Reader Program := fun ts => do
  let (s,ts) ← answer ts
  let ts ← start (if param then [.word "arguments"] else []) (← take decl ts)
  let ts ← take [.rc,.semi] (← ret [.word "arguments"] ts)
  if param then
    let (k,ts) ← textCheck (.word "typeof" :: call []) ts
    let (x,ts) ← textToken (← take [.word "if",.lp,.word "__func",.lp] ts)
    let (w,ts) ← textToken (← take [.rp,ne] ts)
    pure (.twoCalls s x k w,← guardEnd (.plus :: call [.str x]) ts)
  else
    let ts ← rejectIf (call [] ++ [.same,.word "THE_ANSWER"]) [] ts
    let (x,ts) ← textToken (← take [.word "if",.lp,.word "__func",.lp] ts)
    pure (.outer s x,← guardEnd [] (← take [.rp,.same,.str x] ts))

def length (three : Bool) : Reader Program := fun ts => do
  let names : L := [.word "param1",.comma,.word "param2",.comma,.word "param3"]
  let ts ← ret (dot "arguments" "length") (← start (if three then names else []) ts)
  let (a,ts) ← textToken (← take [.rc,.word "if",.lp,.word "__func",.lp] ts)
  let (n,ts) ← numberToken (← take [.rp,ne] ts)
  let ts ← guardEnd (.plus :: call [.str a]) ts
  let (b,ts) ← textToken (← take [.word "if",.lp,.word "__func",.lp] ts)
  let (c,ts) ← textToken (← take [.comma] ts)
  let (x,ts) ← numberToken (← take [.comma] ts)
  let (y,ts) ← numberToken (← take [.comma] ts)
  let (m,ts) ← numberToken (← take [.comma,.word "__func",.rp,ne] ts)
  let args : L := [.str b,.comma,.str c,.comma,.number x,.comma,.number y,.comma,.word "__func"]
  let ts ← guardEnd (.plus :: call args) ts
  if three then pure (.length true a b c x y n m none,ts) else
    let (z,ts) ← numberCheck (call []) ts
    pure (.length false a b c x y n m (some z),ts)

end Read

end JsProof.Test262.CallArguments
