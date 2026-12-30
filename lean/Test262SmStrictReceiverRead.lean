import Test262SmStrictReceiverSyntax

/-!
Direct receiver arguments, immediate bind calls, dot and computed property references, base construction and recursive calls with optional instanceof assertions. An unrecognized suffix rejects the whole source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictReceiver
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)


def explicit (f : Target) (ts : Tokens) : Option (Path × Tokens) := do
  if f.recursive then
    return (.recursive,← take [.lp,.word "false",.rp] ts)
  let t ← take [.dot] ts
  if let some s := take [.word "call",.lp] t then
    let (x,s) ← arg s
    return (.viaCall x,← take [.rp] s)
  let (x,s) ← arg (← take [.word "bind",.lp] t)
  pure (.viaBind x,← take [.rp,.lp,.rp] s)

def base : Tokens → Option (Argument × Tokens)
  | ⟨.lp,_⟩::t => do
    let (v,t) ← arg t
    pure (v,← take [.rp] t)
  | t => arg t

def form (ts : Tokens) : Option (Target × Path × Tokens) := do
  if let some t := take [.word "new"] ts then
    let (f,t) ← target t
    guard (ordinary.contains f)
    return (f,.construct,← take [.lp,.rp] t)
  if let some (f,t) := target ts then
    let (path,t) ← explicit f t
    return (f,path,t)
  let (x,t) ← base ts
  if let some s := take [.lb] t then
    let (f,s) ← aliasName s
    return (f,.method x true,← take [.rb,.lp,.rp] s)
  let (f,s) ← target (← take [.dot] t)
  guard (ordinary.contains f)
  pure (f,.method x false,← take [.lp,.rp] s)

def predicate : Tokens → Option (Option Kind × Tokens)
  | ⟨.word "instanceof",_⟩::t => do
    let (k,t) ← kind t
    pure (some k,t)
  | t => some (none,t)

def observe (ts : Tokens) : Option (Instruction × Tokens) := do
  let t ← take [.dot,.word "sameValue",.lp] ts
  let (f,path,t) ← form t
  let (p,t) ← predicate t
  let (v,t) ← arg (← take [.comma] t)
  pure (.probe ⟨f,path,p,v⟩,← finish (← take [.rp] t))

def instruction : Tokens → Option (Instruction × Tokens)
  | ⟨.word "var",_⟩::t => varDecl t
  | ⟨.word "function",_⟩::t => declaration t
  | ⟨.word "assert",_⟩::t => observe t
  | t => install t

def parseAux : Nat → Tokens → Option Program
  | 0,_ => none
  | _+1,[] => some []
  | n+1,t => do
    let (i,t) ← instruction t
    pure (i::(← parseAux n t))

def parse (ts : Tokens) := parseAux (ts.length+1) ts

end JsProof.Test262.SmStrictReceiver
