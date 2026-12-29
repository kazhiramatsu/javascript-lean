import Test262JSONForwardJobs
import Test262JSONForwardAppendLex
import Test262JSONSourceHelpers

/-! Restricted Script tokens for callback bodies and dense loops.
A diagnostic template can interpolate exactly one bound name. The
surrounding text may not contain escapes, other substitutions or a
line break. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.JSONForwardReplace
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Reader Input)
open PrototypeGuards (consume)
open JSONForwardInputs (Seed)
open GeneratorMeta (ascii)

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | fuel+1,line,'!'::'='::'='::tail => do
    return ⟨.word "#strictNe",line⟩ :: (← scan fuel false tail)
  | fuel+1,line,'!'::tail => do
    return ⟨.word "#not",line⟩ :: (← scan fuel false tail)
  | fuel+1,line,'.'::'.'::'.'::tail => do
    return ⟨.word "#spread",line⟩ :: (← scan fuel false tail)
  | fuel+1,line,c::cs => do
    if c.toNat = 96 then
      let (_,template) ← JSONForwardAppend.chunk cs
      let (name,tail) ← JSONSourceLex.message template
      return ⟨.word "#template",line⟩ :: ⟨.word name,false⟩ :: (← scan fuel false tail)
    if digit c then
      let (xs,rest) ← ObjectBox.Scanner.numeric c cs
      return ObjectBox.Scanner.emit line xs (← scan fuel false rest)
    let (p,rest) ← NumberRange.piece line c cs
    return p.emit line (← scan fuel p.after rest)

def lexAll (s : String) : JsProof.Result Tokens :=
  if s.utf8ByteSize ≤ 131072 then
    match scan (s.utf8ByteSize+1) false (bytes s) with
    | some ts => .ok ts
    | none => JsProof.reject "jsonReplace" "unsupported JSON replacement token"
  else JsProof.reject "jsonReplace" "diagnostic template bound exceeded"

def seed : Reader Seed
  | .number n :: ts => some (.number n,ts)
  | .str s :: ts => some (.text s,ts)
  | .lb :: .str s :: .rb :: ts => some (.array s,ts)
  | .lc :: .word name :: .colon :: .str v :: .rc :: ts => do
    guard (JSONMember.propertyName name && name != "__proto__" && name != "toString")
    return (.record (ascii name) v,ts)
  | _ => none

def seeds : Nat → Reader (List Seed)
  | 0,_ => none
  | _+1,.rb :: ts => some ([],ts)
  | n+1,ts => do
    let (item,ts) ← seed ts
    match ts with
    | .comma :: rest =>
      let (more,left) ← seeds n rest
      return (item::more,left)
    | .rb :: rest => return ([item],rest)
    | _ => none

structure Scope where
  helper : String
  collection : String

def Scope.names (scope : Scope) : List String :=
  if scope.helper.isEmpty then [] else [scope.helper,scope.collection]

def preamble (ts : Input) : Option (Scope × List Seed × Input) := do
  if let .word "function" :: _ := ts then
    let (helper,.word "const" :: .word name :: .eq :: .lb :: ts) ←
      JSONSourceHelpers.compareBody ts | none
    guard (BoundInvocation.distinct [helper,name])
    let (items,.semi :: tail) ← seeds 257 ts | none
    guard (!items.isEmpty)
    return (⟨helper,name⟩,items,tail)
  return (⟨"",""⟩,[],ts)

end JsProof.Test262.JSONForwardReplace
