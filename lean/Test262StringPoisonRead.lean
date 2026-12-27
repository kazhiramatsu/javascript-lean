import Test262StringPoisonObserve

/-! All expressions, parameterless bodies, counter resets and the final
assertion are consumed in order. Names become available only after
initialization and cannot shadow harness functions or one another. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.StringPoison
abbrev lexAll := StringFlagsScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)

def bind (env : Env) (name : String) : Reader (Env × Statement)
  | .decimal 0 :: .semi :: xs => do
    if let some ((obj,msg),rest) := monitorBody env name xs then
      return (({env with guardPair := some (name,obj)},.protect msg),rest)
    guard env.counter.isNone
    return (({env with counter := some name},.reset),xs)
  | .word "undefined" :: .semi :: xs => do
    guard env.cell.isNone
    return (({env with cell := some name},.capture .undef),xs)
  | ts => do
    let (obj,tail) ← source env ts
    return (({env with objects := name :: env.objects},.bind name obj),tail)

def read : Nat → Env → Tokens → Option Program
  | 0,_,_ => none
  | n+1,env,.word "var" :: .word name :: .gt :: xs => do
    guard (env.available name)
    let ((next,cmd),tail) ← bind env name xs
    let more ← read n next tail
    return {more with commands := cmd :: more.commands}
  | n+1,env,ts => do
    if let some ((name,k),[]) := count ts then
      let (watch,_) ← env.guardPair
      guard (watch = name)
      return ⟨[],k⟩
    let (cmd,tail) ← update env ts
    let more ← read n env tail
    return {more with commands := cmd :: more.commands}

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let p ← Parser.read ts.length {} (← Parser.header (StringScripts.Parser.kinds false ts))
  guard (p.commands.any tested)
  return p

end JsProof.Test262.StringPoison
