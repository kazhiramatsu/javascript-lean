import Test262ObjectLineageSyntax

/-!
Closed argument expressions and strict-compatible declarations. Function
bodies can allocate small captured methods or save their receiver's
internal prototype. Reject duplicate parameters and return line breaks.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLineage
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyCall.Read (name)
open ProxyOrigin.Read (sameLine)
open ObjectBox.Read (literal fields literals property)

def simple : List String :=
  ["Object","Function","Array","String","Number","Boolean","Symbol","BigInt",
   "Date","RegExp","Error","EvalError","RangeError","ReferenceError",
   "SyntaxError","TypeError","URIError","AggregateError","JSON","Math"]

def names : Nat → List String → Reader (List String)
  | 0,_,_ => none
  | fuel+1,seen,t => do
    if let some t := take [.rp] t then return (seen.reverse,t)
    let (x,t) ← name t
    guard (!seen.contains x)
    if let some t := take [.rp] t then return ((x::seen).reverse,t)
    names fuel (x::seen) (← take [.comma] t)

def finish (t : Tokens) := take [.rc] ((take [.semi] t).getD t)

def fieldInit (params : List String) (t : Tokens) : Option (Init × Tokens) := do
  if let some t := take [.word "this",.dot] t then
    let (p,t) ← word t
    guard (["name","grade","getName","getGrade","value","valueOf","args","o"].contains p)
    let t ← take [.eq] t
    if let some t := take [.word "arguments"] t then
      guard params.isEmpty
      return (.args p,t)
    if let some t := take [.word "function",.lp,.rp,.lc,.word "return"] t then
      sameLine t
      if let some t := take [.word "this",.dot] t then
        let (q,t) ← word t
        guard (p == "valueOf" && q == "value")
        return (.reader q,← finish t)
      let (x,t) ← name t
      guard (params.contains x)
      return (.capture p x,← finish t)
    let (x,t) ← name t
    return (.copy p x,t)
  let (x,t) ← name t
  guard (!params.contains x)
  return (.note x,← take [.eq,.word "Object",.dot,.word "getPrototypeOf",
    .lp,.word "this",.rp] t)

def inits (params : List String) : Nat → Reader (List Init)
  | 0,_ => none
  | fuel+1,t => do
    if let some t := take [.rc] t then return ([],t)
    let (v,t) ← fieldInit params t
    if let some t := take [.rc] t then return ([v],t)
    let (more,t) ← inits params fuel (← take [.semi] t)
    return (v::more,t)

def functionBody (t : Tokens) : Option (FunctionKind × Tokens) := do
  let (params,t) ← names 10 [] (← take [.lp] t)
  let t ← take [.lc] t
  if let some t := take [.word "return"] t then
    sameLine t
    if let some t := take [.word "arguments"] t then
      guard params.isEmpty
      return (.arguments,← finish t)
    let [x,y] := params | none
    return (.sum x y,← finish (← take [.word x,.plus,.word y] t))
  let (body,t) ← inits params 12 t
  return (.ordinary params body,t)

def atom (t : Tokens) : Option (Atom × Tokens) := do
  if let some (v,t) := literal t then return (.primitive v,t)
  if let some t := take [.word "Symbol",.lp] t then
    if let some t := take [.rp] t then return (.symbol .undef,t)
    let (desc,t) ← literal t
    return (.symbol desc,← take [.rp] t)
  if let some t := take [.word "this"] t then return (.scriptThis,t)
  if let some t := take [.word "function"] t then
    let (kind,t) ← functionBody t
    return (.function kind,t)
  if let some t := take [.lc] t then
    let (values,t) ← fields (t.length+1) t
    return (.literal values,t)
  if let some t := take [.lb] t then
    let (values,t) ← literals .rb (t.length+1) t
    return (.array values,t)
  let (x,t') ← word t
  if simple.contains x then return (.intrinsic x,t')
  let (x,t) ← name t
  return (.reference x,t)

def path : Nat → Reader (List Key)
  | 0,_ => none
  | fuel+1,t => do
    if let some t := take [.lb] t then
      let ⟨.number n,_⟩::t := t | none
      let (more,t) ← path fuel (← take [.rb] t)
      return (Assign.indexKey n::more,t)
    if let some tail := take [.dot] t then
      let (x,tail) ← word tail
      if (take [.lp] tail).isSome then return ([],t)
      guard (["prototype","constructor","isPrototypeOf","now","a","b","x","y",
        "o","args","value","length"].contains x)
      let (more,t) ← path fuel tail
      return (key x::more,t)
    return ([],t)

def operand (t : Tokens) : Option (Operand × Tokens) := do
  let (a,t) ← atom t
  if let .primitive _ := a then return (⟨a,[]⟩,t)
  let (keys,t) ← path 10 t
  return (⟨a,keys⟩,t)

def arguments (stop : Runtime.Lexeme) : Nat → Reader (List Operand)
  | 0,_ => none
  | fuel+1,t => do
    if let some t := take [stop] t then return ([],t)
    let (v,t) ← operand t
    if let some t := take [stop] t then return ([v],t)
    let (more,t) ← arguments stop fuel (← take [.comma] t)
    return (v::more,t)

def missing : Operand := {atom := .primitive .undef}

def one (t : Tokens) : Option (Operand × Tokens) := do
  if let some t := take [.rp] t then return (missing,t)
  let (v,t) ← operand t
  return (v,← take [.rp] t)

end Read
end JsProof.Test262.ObjectLineage
