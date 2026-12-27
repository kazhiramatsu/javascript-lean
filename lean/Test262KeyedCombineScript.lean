import Test262KeyedCombineSyntax

/-!
Accept a single top-level script or a sequence of disjoint lexical
blocks. The observer methods are validated, installed and must never
be called. Reject an update of any const or an unknown binding.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedCombine
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open CompoundAccess (plain)
open KeyedTable (Brand Binding Ctor Initial)

namespace Read
open KeyedTable.Read (Reader take word)

def bumped (name : String) (t : Tokens) : Option Tokens := do
  take [.semi] (← KeyedScan.postfixInc (← take [.word name] t))

def monitor (x : String) (t : Tokens) : Option Tokens := do
  let t ← take [.word x,.lp,.word "...",.word "rest",.rp,.lc] t
  let t ← bumped (x ++ "Count") t
  take [.word "return",.word "super",.dot,.word x,.lp,.word "...",.word "rest",.rp,.semi,.rc] t

def cls : Reader Cmd := fun t => do
  let t ← take [.word "class",.word "MySet",.word "extends",.word "Set",.lc] t
  if let some t := take [.rc] t then return (.cls .plain,t)
  if let some t := take [.word "static",.word "get",.lb,.word "Symbol",.dot,.word "species",
      .rb,.lp,.rp,.lc] t then
    let t ← bumped "count" t
    return (.cls .species,← take [.word "return",.word "Set",.semi,.rc,.rc] t)
  let t ← monitor "size" t
  let t ← monitor "has" t
  let t ← monitor "keys" t
  return (.cls .methods,← take [.rc] t)

def replaceAdder : Reader Cmd := fun t => do
  let t ← take [.eq] (← adder t)
  if let some t := take [.word "originalAdd"] t then return (.restore,t)
  let t ← take [.word "function",.lp,.word "...",.word "rest",.rp,.lc] t
  let t ← bumped "count" t
  return (.patch,← take [.word "return",.word "originalAdd",.dot,.word "apply",.lp,
    .word "this",.comma,.word "rest",.rp,.semi,.rc] t)

def bind (b : Binding) : Reader Cmd := fun t => do
  let (x,t) ← name t
  let (e,t) ← expr (← take [.eq] t)
  return (.bind b x e,t)

def declaration : Reader Cmd := fun t => do
  if let some t := take [.word "const"] t then return ← bind .constant t
  if let some t := take [.word "let"] t then return ← bind .mutableVar t
  if let some t := take [.word "var",.word "count",.eq,.decimal 0] t then
    return (.bind .mutableVar "count" (.literal (.number (.ofNat 0))),t)
  bind .update t

def command : Reader Cmd := fun t => do
  if let some hit := cls t then return hit
  let (cmd,t) ← assertion t <|> replaceAdder t <|> declaration t
  return (cmd,← take [.semi] t)

def flat : Nat → Reader (List Cmd)
  | 0 => fun _ => none
  | n+1 => fun t => do
    if t.isEmpty || (take [.rc] t).isSome then return ([],t)
    let (cmd,t) ← command t
    let (body,t) ← flat n t
    return (cmd::body,t)

def localOnly : Cmd → Bool
  | .cls .. | .patch | .restore => false
  | .bind _ "count" _ => false
  | _ => true

def blocks : Nat → Tokens → Option (List Cmd)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (body,t) ← flat 64 (← take [.lc] t)
    guard (body.all localOnly)
    let more ← blocks n (← take [.rc] t)
    return body ++ (.leave::more)

def read (t : Tokens) : Option (List Cmd) := do
  if (take [.lc] t).isSome then return ← blocks 16 t
  let (body,[]) ← flat 128 t | none
  return body

end Read

def parse (t : Tokens) : Option Program := do
  let body ← Read.read t
  guard (body.any Cmd.observes)
  return ⟨body⟩
end JsProof.Test262.KeyedCombine
