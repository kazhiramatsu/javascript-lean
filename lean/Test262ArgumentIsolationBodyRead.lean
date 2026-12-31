import Test262ArgumentIsolationChildRead

/-! Sloppy and strict arguments diverge at assignments. Ordinary writes and inner checks are compiled to the existing descriptor statements. Both paths of the optional random subscript are checked in full. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentIsolation
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open DescriptorScripts (Statement Expr)
open ArgumentScripts (Frame Steps)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)

def finishReference (sig : Signature) (saved : Option String) : Tokens → Option (Reference × Tokens)
  | ⟨.word "arguments",_⟩::⟨.lb,_⟩::t => do
    if let ⟨.number 0,_⟩::⟨.rb,_⟩::t := t then return (.first false,t)
    let t ← take [.word "Math",.dot,.word "random",.lp,.rp,.word "?",.str [48],
      .colon,.number 0,.rb] t
    return (.first true,t)
  | ⟨.word x,_⟩::t => do
    guard (x == "arguments" || sig.formals.contains x || saved == some x)
    return (.name x,t)
  | _ => none

def operation (sig : Signature) : Tokens → Option (Statement × Tokens)
  | ⟨.word "arguments",_⟩::⟨.lb,_⟩::⟨.number 0,_⟩::⟨.rb,_⟩::
      ⟨.eq,_⟩::⟨.number n,_⟩::⟨.semi,_⟩::t => some (write n,t)
  | ⟨.word name,_⟩::⟨.eq,_⟩::⟨.number n,_⟩::⟨.semi,_⟩::t => do
    guard (sig.formals.contains name)
    return (parameter name n,t)
  | ⟨.word "assert",_⟩::t => do
    let ⟨.word x,_⟩::⟨.comma,_⟩::⟨.number n,_⟩::t ← take [.dot,.word "sameValue",.lp] t | none
    guard (sig.formals.contains x)
    return (.same false (.name x) (nat n),← take [.rp,.semi] t)
  | _ => none

def commands (sig : Signature) : Nat → Tokens → Option (List Statement × Tokens)
  | _,⟨.word "return",_⟩::t => do return ([],← tight t)
  | n+1,ts => do
    let (stmt,t) ← operation sig ts
    let (ss,t) ← commands sig n t
    return (stmt::ss,t)
  | _,_ => none

def alias (upper : Bool) (ts : Tokens) : Option (Option String × List Statement × Tokens) := do
  if upper then
    let t ← take [.word "upper",.eq,.word "arguments",.semi] ts
    return (some "upper",[.assign "upper" (.name "arguments")],t)
  if let ⟨.word "var",_⟩::t := ts then
    let t ← take [.word "o",.eq,.word "arguments",.semi] t
    return (some "o",[.declare "o" (some (.name "arguments"))],t)
  return (none,[],ts)

def action (sig : Signature) (upper : Bool) (ts : Tokens) : Option (Action × Tokens) := do
  if !upper then
    if let ⟨.word "function",_⟩::_ := ts then return ← readInner sig ts
    if sig.strict && (sig.formals == ["code","p"] || sig.formals == ["code"]) then
      let direct := [Lexeme.word "eval",.lp,.word "code",.rp,.semi]
      if let some t := take (direct ++ [.word "return"]) ts then
        return (.direct false,← take [.word "arguments",.semi,.rc] (← tight t))
      if let ⟨.word "return",_⟩::⟨.word "eval",false⟩::t := ts then
        return (.direct true,← take [.lp,.word "code",.rp,.semi,.rc] t)
  let (saved,prefixSteps,t) ← alias upper ts
  let (ss,t) ← commands sig 8 t
  let (ref,t) ← finishReference sig saved t
  return (.ordinary (prefixSteps ++ ss) ref,← take [.semi,.rc] t)

end JsProof.Test262.ArgumentIsolation
