import Test262ArgumentIteratorFramesReadCases

/-! Each body has one terminal observation after up to two updates. Body-local names are not visible to other functions. Generator installation is terminal except for the immediately following spread observation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentIteratorFrames
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open DescriptorScripts (Statement Expr)
open ArgumentScripts (Frame Steps)
open GeneratorMeta (unpack repack)
open Iteration
open ArgumentIsolation (project nat)
open JsProof.Test262.Runtime (Tokens Lexeme)

def writeNumber (head : List Lexeme) (c : Nat → Change) (ts : Tokens) : Option (Action × Tokens) := do
  let (n,t) ← natural (← take (head ++ [.eq]) ts)
  return (.update (c n),← take [.semi] t)

def actionOf (ts : Tokens) : Option (Action × Tokens) := do
  match ts with
  | ⟨.word "assert",_⟩::_ => beforeErase ts
  | ⟨.word "delete",_⟩::t => return (.update .erase,← take (member ++ [.semi]) t)
  | ⟨.word "Object",_⟩::_ => defineOf ts
  | ⟨.word "b",_⟩::_ => writeNumber [.word "b"] .second ts
  | ⟨.word "arguments",_⟩::⟨.dot,_⟩::_ =>
    writeNumber [.word "arguments",.dot,.word "length"] .size ts
  | ⟨.word "arguments",_⟩::⟨.lb,_⟩::⟨.number k,_⟩::t =>
    guard (k < 100)
    writeNumber [.rb] (.index k) t
  | _ => writeNumber member .assignSymbol ts

def queryOf (ts : Tokens) : Option (Query × Tokens) :=
  match ts with
  | ⟨.word "var",_⟩::⟨.word "desc",_⟩::_ => descOf ts
  | ⟨.word "var",_⟩::_ => nextOf ts
  | ⟨.word "arguments",_⟩::_ => generatorOf ts
  | _ => hasOf ts <|> namedOf ts <|> spreadOf none ts

def statements (n : Nat) (ts : Tokens) : Option (Body × Tokens) := do
  if let some (q,t) := queryOf ts then
    if let ⟨.rc,_⟩::tail := t then return (⟨[],q⟩,tail)
  let k+1 := n | none
  let (a,t) ← actionOf ts
  let (b,t) ← statements k t
  return (⟨a::b.before,b.query⟩,t)

def entries (u : Bool) : Nat → Tokens → Option (List Body × Tokens)
  | n+1,ts => do
    let (b,t) ← statements 2 (← header u ts)
    let t ← take [.comma] t
    if let ⟨.rb,_⟩::⟨.semi,_⟩::t := t then return ([b],t)
    let (bs,t) ← entries u n t
    return (b::bs,t)
  | _,_ => none

end JsProof.Test262.ArgumentIteratorFrames
