import Test262FunctionAliasParams

/-!
Variable declarations and anonymous assignments are parsed independently. The name of a named constructor expression is confined to its own scope. Every statement, guard, label and unreachable suffix is consumed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionAlias
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken numberToken)
open FunctionNew.Read (Reader L dot guardEnd rejectIf failure)
open FunctionNew (Form)
open GeneratorMeta (ascii unpack)
open ForInGuard (ne)

namespace Read

def assignment (shared : Bool) : Reader (Nat × Values.Text) := fun ts => do
  let (n,ts) ← numberToken (← take [.lp,.rp,.lc,.word "this",.dot,.word "prop",.eq] ts)
  let ts ← take [.semi] ts
  let ts ← if shared then pure ts else take [.word "var"] ts
  let (s,ts) ← textToken (← take [.word "obj",.eq,.lc,.rc,.semi,.word "obj",.dot,.word "prop",.eq] ts)
  let ts ← take [.semi,.word "obj",.dot,.word "slot",.eq,.word "this",.semi,.word "return"] ts
  pure ((n,s),← take [.word "obj",.semi,.rc] (← tight ts))

def textCheck (v : L) : Reader Values.Text := fun ts => do
  let (x,ts) ← textToken (← take ([.word "if",.lp] ++ v ++ [ne]) ts)
  pure (x,← guardEnd (.plus :: v) ts)

def numberCheck (v : L) : Reader Nat := fun ts => do
  let (x,ts) ← numberToken (← take ([.word "if",.lp] ++ v ++ [ne]) ts)
  pure (x,← guardEnd (.plus :: v) ts)

def probe (shared : Bool) : Reader (Values.Text × Values.Text × Nat) := fun ts => do
  let (g,ts) ← textCheck (if shared then dot "obj" "prop" else [.word "typeof",.word "obj"]) ts
  -- The shared constructor stores and returns the same object. Its
  -- unreachable diagnostic pair may therefore name either alias.
  -- Both guards always read through the actual result, __obj.
  let (y,ts) ← textToken (← take ([.word "if",.lp] ++ dot "__obj" "prop" ++ [ne]) ts)
  let pair (name : String) : Option ((Values.Text × Values.Text × Nat) × Tokens) := do
    let ts ← guardEnd (.plus :: dot name "prop") ts
    let (n,ts) ← numberToken (← take ([.word "if",.lp] ++ dot "__obj" "slot" ++
      [.dot,.word "prop",ne]) ts)
    let ts ← guardEnd (.plus :: (dot name "slot" ++ [.dot,.word "prop"])) ts
    pure ((g,y,n),ts)
  pair "__obj" <|> if shared then pair "obj" else none

def allocation := take [.word "__obj",.eq,.word "new",.word "__FACTORY",.lp,.rp,.semi]

def alias (form : Form) (shared : Bool) : Reader Program := fun ts => do
  match form with
  | .declaration =>
    let ts ← if shared then take [.word "var",.word "obj",.semi] ts else pure ts
    let ts ← allocation (← take [.word "var"] ts)
    let ((g,y,w),ts) ← probe shared ts
    let ((n,x),ts) ← assignment shared (← take [.word "function",.word "__FACTORY"] ts)
    pure (.alias form shared n x g y w,ts)
  | .expression =>
    let ts ← take [.word "var",.word "__FACTORY",.comma,.word "__obj"] ts
    let ts ← if shared then take [.comma,.word "obj"] ts else pure ts
    let ((n,x),ts) ← assignment shared (← take [.semi,.word "__FACTORY",.eq,.word "function"] ts)
    let ((g,y,w),ts) ← probe shared (← allocation (← finish ts))
    pure (.alias form shared n x g y w,ts)

def absent (ts : Tokens) : Option Tokens := do
  let value : L := [.word "typeof",.word "__func"]
  let condition := value ++ [ne,.str (ascii "undefined")]
  rejectIf condition (.plus :: value) ts <|> rejectIf condition [] ts

def privateCtor : Reader Program := fun ts => do
  let ts ← take [.word "var",.word "__obj",.eq,.word "new",.word "function",.word "__func",.lp]
    (← absent ts)
  let (k,ts) ← if let some ts := take [.rp,.lc,.word "this",.dot,.word "prop",.eq] ts then do
      let (n,ts) ← numberToken ts
      pure (PrivateName.Kind.constant n,← take [.semi,.rc,.semi] ts)
    else do
      let ts ← take [.word "arg",.rp,.lc,.word "this",.dot,.word "prop",.eq,.word "arg",.semi] ts
      if let some ts := take [.word "return"] ts then do
        let ts ← take [.lc,.word "feat",.colon,.increment,.word "arg",.rc] (← tight ts)
        let ts ← take [.rc,.lp,.number 5,.rp,.semi] (← finish ts)
        pure (PrivateName.Kind.replacement,ts)
      else do
        let (n,ts) ← numberToken (← take [.rc,.lp] ts)
        pure (PrivateName.Kind.parameter n,← take [.rp,.semi] ts)
  let (n,ts) ← match k with
    | .replacement => do
      let ts ← FunctionReturn.Read.guardField "__obj" "prop" "undefined" ts
      numberCheck (dot "__obj" "feat") ts
    | _ => numberCheck (dot "__obj" "prop") ts
  pure (.expression k n,← absent ts)

end Read

def grammar (ts : Tokens) :=
  Read.name ts <|> Read.argument .foo ts <|> Read.argument .circle ts <|>
  Read.argument .exponential ts <|> Read.copy false ts <|> Read.copy true ts <|>
  Read.alias .declaration false ts <|> Read.alias .declaration true ts <|>
  Read.alias .expression false ts <|> Read.alias .expression true ts <|>
  Read.privateCtor ts <|> Read.nested ts

end JsProof.Test262.FunctionAlias
