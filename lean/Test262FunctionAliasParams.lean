import Test262FunctionAliasLex

/-!
The nested call reader consumes all delimiters. Unreachable diagnostic expressions are still syntax checked. Scalar arguments require an exact repeat of the asserted value. A line terminator is forbidden before postfix ++.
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

def name : Reader Program := fun ts => do
  let ts ← take [.word "function",.word "f1",.lp,.rp,.lc,.word "return"] ts
  let (n,ts) ← numberToken (← tight ts)
  let (tag,ts) ← textToken (← take [.semi,.rc,.word "if",.lp,.word "typeof",.lp,.word "f1",.rp,ne] ts)
  pure (.name n tag,← failure [] (← take [.rp] ts))

def chain : Nat → Reader Nat
  | 0,_ => none
  | n+1,ts => do
    let ts ← take [.lp,.word "function",.lp,.rp,.lc] ts
    let (more,ts) ← if let some ts := take [.rc] ts then pure (0,ts)
      else do
        let (m,ts) ← chain n ts
        pure (m+1,← take [.rc] (← finish ts))
    pure (more,← take [.rp,.lp,.rp] ts)

def nested : Reader Program := fun ts => do
  let (n,ts) ← chain ts.length ts
  pure (.chain n,← finish ts)

def checkArg (x : ObjectArgument.Scalar) (v : L) (ts : Tokens) : Option Tokens := do
  let (a,ts) ← scalar (← take ([.word "if",.lp] ++ v ++ [ne]) ts)
  guard (a = x)
  guardEnd (.plus :: v) ts

theorem repeated {x v ts endTs} (ok : checkArg x v ts = some endTs) :
    ∃ t u, take ([.word "if",.lp] ++ v ++ [ne]) ts = some t ∧ scalar t = some (x,u) ∧
      guardEnd (.plus :: v) u = some endTs := by
  obtain ⟨t,head,ok⟩ := unpack ok
  obtain ⟨⟨a,u⟩,read,ok⟩ := unpack ok
  obtain ⟨u₀,same,last⟩ := unpack ok
  cases u₀
  have eq : a = x := ScopeEval.allowed same
  cases eq
  exact ⟨_,_,head,read,last⟩

def argument (field : ObjectArgument.Field) : Reader Program := fun ts => do
  let ts ← take [.word "function",.word "__func",.lp] ts
  let ts ← if field.direct then
      take [.word "__arg",.rp,.lc,.word "__arg",.dot,.word field.name,.eq] ts
    else take [.rp,.lc,.word "arguments",.lb,.number 0,.rb,.lb,.str (ascii field.name),.rb,.eq] ts
  let (x,ts) ← scalar ts
  let ts ← take [.semi,.rc,.word "var",.word "__obj",.eq,.lc,.rc,.semi,.word "__func",
    .lp,.word "__obj",.rp,.semi] ts
  pure (.argument field x,← checkArg x (dot "__obj" field.name) ts)

def copyError (ts : Tokens) : Option Tokens := do
  let ts ← tight (← take [.rp,.lc,.word "throw"] ts)
  let (_,ts) ← textToken (← take [.word "new",.word "Test262Error",.lp] ts)
  let (_,ts) ← textToken (← take [.plus,.word "x",.plus] ts)
  let (_,ts) ← textToken (← take [.plus,.word "y",.plus] ts)
  let (_,ts) ← textToken (← take [.plus,.word "a",.plus] ts)
  take [.plus,.word "b",.rp,.semi,.rc] ts

def copy (fixed : Bool) : Reader Program := fun ts => do
  let ts ← if fixed then take [.word "var",.word "__func",.comma,.word "y",.comma,.word "b",.semi] ts
    else pure ts
  let (form,ts) ← if let some ts := take [.word "function",.word "__func"] ts then
      pure (Form.declaration,ts)
    else do
      let ts ← take [.word "__func",.eq,.word "function"] ts
      pure (Form.expression,ts)
  let ts ← tight (← take [.lp,.word "arg1",.comma,.word "arg2",.rp,.lc,.word "arg1"] ts)
  let (suffix,ts) ← textToken (← take [.increment,.semi,.word "arg2",.addEq] ts)
  let (a,ts) ← textToken (← take [.semi,.rc,.semi,.word "var",.word "x",.eq,.number 1,.semi,.word "y",
    .eq,.number 2,.semi,.word "var",.word "a",.eq] ts)
  let (b,ts) ← textToken (← take [.word "b",.eq] (← finish ts))
  let ts ← take [.semi,.word "__func",.lp,.word "x",.comma,.word "a",.rp,.semi,
    .word "__func",.lp,.word "y",.comma,.word "b",.rp,.semi] ts
  let (ea,ts) ← textToken (← take [.word "if",.lp,.word "x",ne,.number 1,.word "||",
    .word "y",ne,.number 2,.word "||",.word "a",ne] ts)
  let (eb,ts) ← textToken (← take [.word "||",.word "b",ne] ts)
  pure (.copy fixed form a b suffix ea eb,← copyError ts)

end Read

end JsProof.Test262.FunctionAlias
