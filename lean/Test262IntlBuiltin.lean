import Test262IntlBuiltinRun

set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.IntlBuiltin
open Objects
open GeneratorMeta (V key ascii flag str)
open TemporalBuiltin (Parents Target Live)
open Constructors (Binds)

abbrev Tokens := Runtime.Tokens
def lexAll := IntrinsicVerify.lexAll
namespace Read
open ProtoRealm.Read (word take Reader)
open JsProof.Test262.Runtime (Lexeme)
open IntrinsicVerify.Read (assertion)
open ProxyCall.Read (assertionEnd)

def ctorTokens (x : String) : List Lexeme := [.word "Intl",.dot,.word x]

def reference : Site → List Lexeme
  | .constructor owner => ctorTokens owner
  | .member m =>
    let owner := if m.intl then ctorTokens m.owner else [.word m.owner]
    owner ++ (if m.prototype then [.dot,.word "prototype"] else []) ++ [.dot,.word m.name]

def target (ts : Tokens) : Option (Site × Tokens) := do
  let (root,t) ← word ts
  let (owner,t) ← if root = "Intl" then word (← take [.dot] t) else some (root,t)
  if root = "Intl" && (owner = "supportedValuesOf" || owner = "getCanonicalLocales") then
    return (.member ⟨false,root,false,owner⟩,t)
  if let some u := take [.dot,.word "prototype",.dot] t then
    let (name,u) ← word u
    return (.member ⟨root == "Intl",owner,true,name⟩,u)
  if let some u := take [.dot] t then
    let (name,u) ← word u
    return (.member ⟨root == "Intl",owner,false,name⟩,u)
  guard (root = "Intl")
  return (.constructor owner,t)

def ending : Tokens → Option Tokens
  | ⟨.comma,_⟩::⟨.str _,_⟩::⟨.plus,_⟩::⟨.str _,_⟩::t => take [.rp,.semi] t
  | t => assertionEnd t

def tag := assertion ++ [.word "Object",.dot,.word "prototype",.dot,
    .word "toString",.dot,.word "call",.lp]
def extensible : List Lexeme := [.word "assert",.lp,.word "Object",.dot,.word "isExtensible",.lp]
def parent := assertion ++ [.word "Object",.dot,.word "getPrototypeOf",.lp]

def common (xs : List Lexeme) (fn : Bool) (t : Tokens) : Option Tokens := do
  let t ← ending (← take (extensible ++ xs ++ [.rp]) t)
  ending (← take (parent ++ xs ++ [.rp,.comma,
    .word (if fn then "Function" else "Object"),.dot,.word "prototype"]) t)

def helper (xs : List Lexeme) (t : Tokens) : Option Unit := do
  let [] ← ending (← take (assertion ++ [.word "isConstructor",.lp] ++ xs ++
    [.rp,.comma,.word "false"]) t) | none

def functionAssertions (helperNeeded : Bool) (xs : List Lexeme) (t : Tokens) : Option Unit := do
  let t ← ending (← take [.rp,.comma,.str (ascii "[object Function]")] t)
  let t ← common xs true t
  if helperNeeded then
    let t ← ending (← take (assertion ++ xs ++ [.dot,.word "hasOwnProperty",.lp,
      .str (ascii "prototype"),.rp,.comma,.word "false"]) t)
    helper xs t
  else guard t.isEmpty

def standard (s : Site) := functionAssertions s.helper

def ordinary (ts : Tokens) : Option Program := do
  if let some u := take [.word "const"] ts then
    let (alias,u) ← word u
    let (s,u) ← target (← take [.eq] u)
    let t ← take ([.semi] ++ tag ++ [.word alias]) u
    standard s [.word alias] t
    return ⟨s,.localName alias⟩
  let (s,t) ← target (← take tag ts)
  standard s (reference s) t
  return ⟨s,.literal⟩

def typed (ts : Tokens) : Option Program := do
  let (s,t) ← target (← take (assertion ++ [.word "typeof"]) ts)
  let xs := reference s
  let t ← ending (← take [.comma,.str (ascii "function")] t)
  let t ← ending (← take ([.word "assert",.lp,.bang,.word "Object",.dot,.word "prototype",
    .dot,.word "hasOwnProperty",.dot,.word "call",.lp] ++ xs ++
    [.comma,.str (ascii "prototype"),.rp]) t)
  let t ← common xs true t
  let [] ← ending (← take ([.word "assert",.lp,.bang,.word "isConstructor",.lp] ++ xs ++
    [.rp]) t) | none
  return ⟨s,.typeCheck⟩

def construction (ts : Tokens) : Option Program := do
  let ⟨.arrow,false⟩ :: t ← take [.word "assert",.dot,.word "throws",.lp,
    .word "TypeError",.comma,.lp,.rp] ts | none
  let (s,t) ← target (← take [.lc,.word "new"] t)
  let t ← ending (← take [.lp,.rp,.semi,.rc] t)
  helper (reference s) t
  return ⟨s,.throws⟩
end Read

def parse (ts : Tokens) : Option Program :=
  Read.ordinary ts <|> Read.typed ts <|> Read.construction ts

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict helper p

theorem pass {src header body : String} {ts : Tokens} {p : Program} {helper : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check helper p = true) (strict : Bool) : Pass helper strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.IntlBuiltin
