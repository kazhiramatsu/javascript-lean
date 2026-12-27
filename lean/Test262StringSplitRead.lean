import Test262StringSplitObserve

/-! A closed Script with a single observed call. Helper bindings are
fresh and cannot shadow intrinsics or harness variables. The source
names of both operands and every control-flow variable are checked
before projection to the value-level specification. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.StringSplit
abbrev lexAll := StringSplitScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)

def expected (env : Scope) : Reader Scope
  | .word "var" :: .word name :: .gt :: .lb :: xs => do
    guard (env.safe name && env.reference.isNone)
    let (values,.semi :: rest) ← strings xs.length xs | none
    return ({env with names := name :: env.names,reference := some (name,values)},rest)
  | xs => some (env,xs)

def declarations (env : Scope) : Nat → Reader Scope
  | 0 => fun xs => some (env,xs)
  | k+1 => fun ts => do
    let .word "var" :: .word name :: .gt :: xs := ts | return (env,ts)
    guard (env.safe name)
    if let .lb :: _ := xs then
      let (next,tail) ← expected env ts
      return ← declarations next k tail
    let next := {env with names := name :: env.names}
    if let some (p,.semi :: rest) := regexp xs then
      guard (env.alias.isNone)
      return ← declarations {next with alias := some (name,p)} k rest
    if let some (v,.semi :: rest) := receiver xs then
      guard (env.bound.isNone)
      return ← declarations {next with bound := some (name,v)} k rest
    return (env,ts)

def read (ts : Tokens) : Option Program := do
  let (env,tail) ← declarations {} 3 ts
  let (target,.word "var" :: .word name :: .gt :: rest) ←
    transfer (env.bound.map Prod.fst) tail | none
  guard (env.safe name)
  let (v,.dot :: .word "split" :: .lp :: xs) ← reference env.bound rest | none
  let ((sep,d),.semi :: ys) ← args env.alias xs | none
  let (next,zs) ← expected {env with names := name :: env.names} ys
  return ⟨v,target,sep,d,← observe next name zs⟩

end Parser

def parse (ts : Lex.Tokens) := Parser.read (StringScripts.Parser.kinds false ts)

end JsProof.Test262.StringSplit
