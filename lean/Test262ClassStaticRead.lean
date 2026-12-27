import Test262ClassStaticSyntax

/-!
Read all five successive definitions. Each expected name array is
independent of the source member. The only implicit statement boundary
is an assertion followed by a fresh declaration on a new line.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassStatic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Properties (Fields Applies)

namespace Read
open ProtoRealm.Read (take word)
open ProxyOrigin.Read (sameLine)
open ObjectBox.Read (assertionEnd)
open ClassDefault.Read (same)

def poison (t : Tokens) : Option (Text × Tokens) := do
  let t ← take [.word "throw"] t
  sameLine t
  let (first,t) ← text (← take [.word "new",.word "Test262Error",.lp] t)
  if let some t := take [.plus] t then
    let (last,t) ← text t
    return (first ++ last,← take [.rp,.semi,.rc] t)
  return (first,← take [.rp,.semi,.rc] t)

def body (conditional : Bool) (t : Tokens) : Option (Code × Tokens) := do
  if conditional then
    let t ← take [.word "if",.lp,.word "isDefined",.rp,.lc,.word "return"] t
    sameLine t
    let (result,t) ← text t
    let (msg,t) ← poison (← take [.semi,.rc] t)
    return (.conditional result msg,t)
  let (msg,t) ← poison t
  return (.throws msg,t)

def starter (kind : Kind) := take (match kind with
  | .method => [] | .generator => [.star] | .getter => [.word "get"] | .setter => [.word "set"])

def main (kind : Kind) (cls : String) (ordered : Bool) (t : Tokens) : Option (Element × Tokens) := do
  let t ← starter kind (← take [.word "static"] t)
  let (name,t) ← if cls = "B" then
      (take [.lb,.word "attr",.rb] t).map (fun t => (Name.variable "attr",t))
    else (fieldKey t).map (fun (x,t) => (Name.fixed x,t))
  let t ← if kind = .setter then take [.lp,.word "_",.rp,.lc] t else take [.lp,.rp,.lc] t
  let (code,t) ← body (decide (cls = "C") && !ordered) t
  return (⟨name,.fn kind code⟩,t)

def first (t : Tokens) : Option (List Element × Tokens) := do
  let (msg,t) ← poison (← take [.word "static",.word "method",.lp,.rp,.lc] t)
  return ([⟨.fixed (GeneratorMeta.ascii "method"),.fn .method (.throws msg)⟩],t)

def setFlag (t : Tokens) : Option (Init × Tokens) := do
  let (b,t) ← word (← take [.word "isDefined",.eq] t)
  guard (b = "true" ∨ b = "false")
  return (some ("isDefined",flag (b == "true")),← take [.semi] t)

def beginGroup (ordered : Bool) (cls : String) (t : Tokens) : Option (Init × Tokens) := do
  if cls = "B" then
    let (attr,t) ← text (← take [.word "var",.word "attr",.eq] t)
    return (some ("attr",.primitive (.text attr)),← take [.semi] t)
  if cls = "C" ∧ ordered = false then return ← setFlag (← take [.word "var"] t)
  return (none,t)

def names : Nat → Tokens → Option (List Text × Tokens)
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← text t
    if let some t := take [.rb] t then return ([x],t)
    let (xs,t) ← names n (← take [.comma] t)
    return (x::xs,t)

def endOrder : Tokens → Option Tokens
  | [] => some []
  | ⟨.semi,_⟩::rest => some rest
  | ⟨.word id,true⟩::rest =>
    if id = "var" ∨ id = "class" then some (⟨.word id,true⟩::rest) else none
  | _ => none

def order (cls : String) (t : Tokens) : Option (Observation × Tokens) := do
  let (xs,t) ← names 12 (← take [.word "assert",.dot,.word "compareArray",.lp,.word "Object",
    .dot,.word "getOwnPropertyNames",.lp,.word cls,.rp,.comma,.lb] t)
  return (.order xs,← endOrder (← take [.rp] t))

def assertion (cls : String) (t : Tokens) : Option (Observation × Tokens) := do
  let t ← same t
  if let some t := take [.word "typeof"] t then
    let (name,t) ← fieldKey (← take [.word cls,.dot] t)
    let (want,t) ← text (← take [.comma] t)
    return (.typeof name want,← assertionEnd t)
  let (name,t) ← fieldKey (← take [.word cls,.dot] t)
  let (want,t) ← ProxyOrigin.Read.literal (← take [.comma] t)
  return (.read name want,← assertionEnd t)

def group (ordered : Bool) (cls : String) (kind : Kind) (t : Tokens) : Option (Group × Tokens) := do
  let (before,t) ← beginGroup ordered cls t
  let t ← take [.word "class",.word cls,.lc] t
  let (prior,t) ← if cls = "A" then first t else some ([],t)
  let (element,t) ← main kind cls ordered t
  let t ← take [.rc] t
  let (after,t) ← if cls = "C" ∧ ordered = false then setFlag t else some (none,t)
  let (query,t) ← if ordered then order cls t else assertion cls t
  return (⟨cls,before,prior ++ [element],after,query⟩,t)

def series (ordered : Bool) (t : Tokens) : Option Program := do
  let (a,t) ← group ordered "A" .method t
  let (b,t) ← group ordered "B" .method t
  let (c,t) ← group ordered "C" .getter t
  let (d,t) ← group ordered "D" .setter t
  let (e,[]) ← group ordered "E" .generator t | none
  return .series ordered [a,b,c,d,e]

end Read

def parse (t : Tokens) :=
  Read.lockedMethod .method t <|> Read.lockedMethod .generator t <|>
  Read.lockedMethod .getter t <|> Read.lockedMethod .setter t <|>
  Read.lockedFields t <|> Read.series false t <|> Read.series true t
end JsProof.Test262.ClassStatic
