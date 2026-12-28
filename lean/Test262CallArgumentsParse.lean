import Test262CallArgumentsScope

/-!
Function and eval can be shadowed here only as explicitly grammar-checked forms. The earlier expression is fully consumed before any name is read from the body.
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

def snapshot : Reader Program := fun ts => do
  let ts ← take [.word "var",.word "args",.semi,.word "function",.word "f",.lp,.word "x",
    .eq,.word "args",.eq,.word "arguments",.rp,.lc] ts
  let (func,ts) ← if let some t := take [.word "let",.word "arguments",.semi] ts then
      pure (false,t)
    else do
      let t ← take [.word "function",.word "arguments",.lp,.rp,.lc,.rc] ts
      pure (true,t)
  let (kind,ts) ← textToken (← take ([.rc,.word "f",.lp,.rp,.semi] ++ Completions.same ++
    [.word "typeof",.word "args",.comma]) ts)
  let (n,ts) ← numberToken (← take ([.rp,.semi] ++ Completions.same ++ dot "args" "length" ++ [.comma]) ts)
  pure (.snapshot func kind n,← take [.rp,.semi] ts)

def evalParam : Reader Program := fun ts => do
  let ts ← take [.word "let",.word "exprCallCount",.eq,.number 0,.semi,.word "let",.word "evalValue",
    .eq,.lc,.rc,.semi,.word "function",.word "foo",.lp,.word "eval",.rp,.lc] ts
  let (n,ts) ← numberToken (← take (Completions.same ++ [.word "eval",.comma,.word "evalValue",.rp,
    .semi,.word "exprCallCount",.addEq,.number 1,.semi,.rc,.word "foo",.lp,.word "evalValue",.rp,
    .semi] ++ Completions.same ++ [.word "exprCallCount",.comma]) ts)
  pure (.parameterEval n,← take [.rp,.semi] ts)

def noBody (d : Names.Definition) : Reader Program := fun ts => do
  let params : L := match d with
    | .duplicate trailing => [.word "a",.comma,.word "a"] ++ (if trailing then [.comma] else [])
    | .parameterArguments => [.word "arguments"]
    | .parameterEval => [.word "eval"]
    | _ => []
  let ts ← take ([.word "function",.word (Names.name d),.lp] ++ params ++ [.rp,.lc,.rc]) ts
  pure (.declaration d,← finish ts)

def emptyCall (x : String) (trailing : Bool) :=
  take ([.word "function",.word x,.lp,.rp,.lc,.rc] ++ (if trailing then [.semi] else []) ++
    [.word x,.lp,.rp,.semi])

def spacing : Reader Program := fun ts => do
  let ts ← emptyCall "x" true ts
  let ts ← emptyCall "y" true ts
  let ts ← emptyCall "z" true ts
  pure (.whitespace,← emptyCall "w" false ts)

end Read

open Read

def grammar (ts : Tokens) :=
  snapshot ts <|> evalParam ts <|> Read.dropIndex ts <|> formal ts <|>
  written false ts <|> written true ts <|> shadow false ts <|> shadow true ts <|>
  deletion false false ts <|> deletion false true ts <|> deletion true false ts <|>
  deletion true true ts <|> length true ts <|> length false ts <|>
  noBody .globalArguments ts <|> noBody .globalEval ts <|> noBody .parameterArguments ts <|>
  noBody .parameterEval ts <|> noBody (.duplicate false) ts <|> noBody (.duplicate true) ts <|>
  spacing ts

end JsProof.Test262.CallArguments
