import Test262EvalErrorsSyntax

/-! Tokenize the evaluated string separately. Tokens from a decoded
string cannot be confused with directives, comments or declarations of
the caller. Reject a truncated token stream before producing any facts. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.EvalErrors.Inner
open Values Negative DescriptorScripts

open Bindings

def directive : Tokens → Bool × Tokens
  | .directive :: .mark ';' :: tail => (true,tail)
  | tokens => (false,tokens)

private def name (localMode : Bool) (x : String) : Rule :=
  .binding (.name { alwaysStrict := localMode } true x)

private def ends : Tokens → Bool
  | [] | [.mark ';'] => true
  | _ => false

private def body (localMode : Bool) : Tokens → Option (Facts × Tokens)
  | .mark '}' :: tail => some ([],tail)
  | .word kw :: .word x :: .mark ';' :: .mark '}' :: tail => do
    guard (kw.raw "var")
    return ([name localMode x.text],tail)
  | .word x :: .mark '=' :: .digit _ :: .digit _ :: .mark ';' :: .mark '}' :: tail
  | .word x :: .mark '=' :: .digit _ :: .mark ';' :: .mark '}' :: tail =>
    some ([.writes localMode x.text],tail)
  | _ => none

private def functionBody (id : Option String) (xs : Tokens) : Option (Facts × Tokens) := do
  let .mark '(' :: rest := xs | none
  let (ps,.mark '{' :: inside) ← formals 16 rest | none
  let (localMode,statements) := directive inside
  let (inner,tail) ← body localMode statements
  let declared := id.toList.map (name localMode)
  let params := (boundNames ps.parameters).map (name localMode)
  let signature := Rule.binding (.params false .function localMode ps.parameters)
  return (signature :: ps.rules.map Rule.binding ++ declared ++ params ++ inner,tail)

private def definition : Tokens → Option (Facts × Tokens)
  | .word kw :: .word id :: xs => do
    guard (kw.raw "function")
    functionBody (some id.text) xs
  | .word kw :: xs => do
    guard (kw.raw "function")
    functionBody none xs
  | _ => none

private def grouped (xs : Tokens) : Option Facts := do
  let (qs,tail) ← definition xs
  match tail with
  | .mark ')' :: .mark '(' :: .mark ')' :: rest
  | .mark '(' :: .mark ')' :: .mark ')' :: rest
  | .mark ')' :: rest =>
    guard (ends rest)
    return qs
  | _ => none

private def declaration (id : Names.Spelled) (xs : Tokens) : Option Facts := do
  let (qs,tail) ← functionBody (some id.text) xs
  match tail with
  | .mark ';' :: .word y :: .mark '(' :: .mark ')' :: rest =>
    guard (y.text == id.text && ends rest)
  | _ => guard (ends tail)
  return qs

private def variableStatement (x : String) : Tokens → Option Facts
  | .mark '=' :: .word kw :: tail => do
    guard (kw.raw "function")
    let (qs,rest) ← definition (.word kw :: tail)
    guard (ends rest)
    return name false x :: qs
  | .mark '=' :: .mark '{' :: .mark '}' :: .mark ';' :: .word kw :: .mark '(' ::
    .word _ :: .mark ')' :: .mark '{' :: .mark '}' :: tail => do
    guard (kw.raw "with" && ends tail)
    return [name false x,.withStatement]
  | .mark '=' :: .digit _ :: tail =>
    if ends tail then some [name false x] else none
  | tail => if ends tail then some [name false x] else none

def statements : Tokens → Option Facts
  | .word kw :: .word x :: tail =>
    if kw.raw "function" then declaration x tail
    else if kw.raw "var" then variableStatement x.text tail
    else none
  | .word kw :: .mark '{' :: .mark '}' :: .word handler :: .mark '(' :: .word x ::
    .mark ')' :: .mark '{' :: .mark '}' :: tail => do
    guard (kw.raw "try" && handler.raw "catch" && ends tail)
    return [name false x.text]
  | .mark '(' :: rest => grouped rest
  | _ => none

def decode (ts : Tokens) : Option (Bool × Facts) := do
  let (directive,rest) := directive ts
  return (directive,← statements rest)

def scan (p : Program) : Option Tokens := do
  guard (p.text.all (fun n => n < 128))
  let (ts,tail) := window (p.text.length+1) p.input
  guard tail.rest.isEmpty
  return ts

def reason (p : Program) (strict : Bool) : Option Rule := do
  let ts ← scan p
  let (directive,qs) ← decode ts
  first (p.caller strict || directive) qs

end JsProof.Test262.EvalErrors.Inner
