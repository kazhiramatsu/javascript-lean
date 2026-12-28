import Test262ReflectDataRun

set_option backward.match.sparseCases false
namespace JsProof.Test262.ReflectData
open DescriptorScripts.Parser (Tokens Reader)
open Objects.Reflection (Method)
open Values (Text)

abbrev lexAll := SearchScripts.lexAll

def argument (e : DataTerm) := atom e || literal e

def arguments : Nat → Reader (List DataTerm)
  | 0,_ => none
  | n+1,ts => do
    let (term,rest) ← DescriptorScripts.Parser.expr ts
    guard (argument term)
    match rest with
    | .rp :: tail => return ([term],tail)
    | .comma :: tail => do
      let (args,last) ← arguments n tail
      return (term::args,last)
    | _ => none

def supported : Method → Bool
  | .erase | .has | .own | .read | .write | .extensible | .prevent => true
  | _ => false

def call : Reader (Method × List DataTerm)
  | .word "Reflect" :: .dot :: .word method :: .lp :: ts => do
    let m ← ReflectAbrupt.method method
    guard (supported m)
    let (args,rest) ← arguments ts.length ts
    return ((m,args),rest)
  | _ => none

def apply (use : Use) (ts : Tokens) : Option (Command × Tokens) := do
  let ((m,vs),.semi :: rest) ← call ts | none
  return (.invoke use m vs,rest)

def finish : Tokens → Option Tokens
  | .comma :: .text _ :: .rp :: .semi :: ts | .rp :: .semi :: ts => some ts
  | _ => none

def same : Reader Command
  | .word "Reflect" :: xs => do
    let ((m,args),.comma :: rest) ← call (.word "Reflect" :: xs) | none
    let (expected,tail) ← DescriptorScripts.Parser.expr rest
    guard (value expected)
    return (.invoke (.compare expected) m args,← finish tail)
  | ts => do
    let (lhs,.comma :: rest) ← DescriptorScripts.Parser.expr ts | none
    let (rhs,tail) ← DescriptorScripts.Parser.expr rest
    guard (value rhs)
    let final ← finish tail
    match lhs with
    | .apply .own obj key _ =>
      guard (atom obj && atom key)
      return (.own obj key rhs,final)
    | _ =>
      guard (value lhs)
      return (.setup (.same false lhs rhs),final)

def stringList : Tokens → Option (List Text × Tokens)
  | .text s :: .comma :: xs => do
    let (ss,rest) ← stringList xs
    return (s::ss,rest)
  | .text s :: .rb :: tail => some ([s],tail)
  | .rb :: tail => some ([],tail)
  | _ => none

def compareNames : Reader Command
  | .word "Object" :: .dot :: .word "getOwnPropertyNames" :: .lp :: .word x ::
    .rp :: .comma :: .lb :: ts => do
    guard (nameOK x)
    let (expected,rest) ← stringList ts
    return (.keys x expected,← finish rest)
  | _ => none

end JsProof.Test262.ReflectData
