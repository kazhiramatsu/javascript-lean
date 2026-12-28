import Test262StaticArrowRun

/-!
Parse the complete Script in the chosen edition. Static blocks and arrow bodies have distinct scopes. The linear reader rejects calls, a line break before the arrow, invalid asynchronous heads, extra declarations and unconsumed tokens. Draft using requires no line break before the binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StaticArrow
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take tight start)

def lex := AsyncFromSync.lexAll

def declaration (ts : Tokens) : Option (Binding × Tokens) := do
  if let some t := take [.word "class",.word "await",.lc,.rc] ts then
    pure (.className,t)
  else if let some t := take [.word "const",.word "await",.eq,.number 0,.semi] ts then
    pure (.lexicalConst,t)
  else if let some t := take [.word "function",.word "await",.lp,.rp,.lc,.rc] ts then
    pure (.functionName,t)
  else if let some t := take [.word "let",.word "await",.semi] ts then
    pure (.lexicalLet,t)
  else if let some t := take [.word "try",.lc,.rc,.word "catch",.lp,.word "await",.rp,.lc,.rc] ts then
    pure (.catchParameter,t)
  else if let some t := take [.word "var",.lb,.word "await",.rb,.eq,.lb,.rb,.semi] ts then
    pure (.varArray,t)
  else if let some t := take [.word "var",.lc,.word "await",.rc,.eq,.lc,.rc,.semi] ts then
    pure (.varObject,t)
  else if let some t := start "using" ts then
    pure (.usingName,← take [.word "await",.eq,.word "null",.semi] t)
  else pure (.varName,← take [.word "var",.word "await",.semi] ts)

def statement (ts : Tokens) : Option (Program × Tokens) := do
  if let some t := take [.lp] ts then
    let (z,t) ← if let some u := start "async" t then pure (Zone.asynchronous,u)
      else pure (Zone.ordinary,t)
    let t ← tight (← take [.lp,.rp] t)
    let (b,t) ← declaration (← take [.arrow,.lc] t)
    pure (⟨z,b⟩,← take [.rc,.rp,.semi] t)
  else
    let (b,t) ← declaration ts
    pure (⟨.directly,b⟩,t)

def read (ts : Tokens) : Option Program := do
  let (p,t) ← statement (← take [.word "class",.word "C",.lc,.word "static",.lc] ts)
  let [] ← take [.rc,.rc] t | none
  pure p

def parseIn (d : Bool) (ts : Tokens) : Option Program := do
  let p ← read ts
  guard (belongs d p)
  pure p

theorem exclusive {d ts p} (hit : parseIn d ts = some p) :
    parseIn (!d) ts = none := by
  obtain ⟨a,ok,hit⟩ := GeneratorMeta.unpack hit
  obtain ⟨_,ok₂,_⟩ := GeneratorMeta.unpack hit
  have same : a.binding.draftOnly = d := of_decide_eq_true (GeneratorMeta.guarded ok₂)
  unfold parseIn
  rw [ok]
  simp only [bind,Option.bind,belongs,same]
  cases d <;> rfl

end JsProof.Test262.StaticArrow
