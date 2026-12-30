import Test262SmAsyncPropertyExec

/-!
Closed name vocabulary with distinct literal keys, one empty ordinary method form, ordered lexical bindings and checks. Each block ends with an explicit assertion. Lexical conflicts, malformed syntax and missing values cannot be mistaken for escaping or returning a default.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmAsyncProperty
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open GeneratorMeta (World fn unpack repack)
open FunctionNew (deny)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

abbrev lex := HarnessSelf.lex

def ident : Tokens → Option (Name × Tokens)
  | ⟨.word "async",_⟩::t => some (.main,t)
  | ⟨.word "a",_⟩::t => some (.alias,t)
  | ⟨.word "other",_⟩::t => some (.other,t)
  | _ => none

def optional (l : Lexeme) (ts : Tokens) : Option (Option Nat × Tokens) := do
  if let some rest := take [l] ts then
    let (n,t) ← numberToken rest
    pure (some n,t)
  else pure (none,ts)

def entry (ts : Tokens) : Option (Field × Tokens) := do
  let (x,t) ← ident ts
  let (v,u) ← optional .colon t
  pure (⟨x,v⟩,u)

def binding (ts : Tokens) : Option (Binding × Tokens) := do
  let (x,t) ← ident ts
  let (y,u) ← match t with
    | ⟨.colon,_⟩::rest => ident rest
    | _ => some (x,t)
  let (d,v) ← optional .eq u
  pure (⟨x,y,d⟩,v)

def entries (one : Tokens → Option (α × Tokens)) : Nat → Tokens → Option (List α × Tokens)
  | 0,_ => none
  | n+1,ts => do
    let (value,t) ← one ts
    match t with
    | ⟨.rc,_⟩::u => pure ([value],u)
    | ⟨.comma,_⟩::u =>
      let (rest,v) ← entries one n u
      pure (value::rest,v)
    | _ => none

def literal (ts : Tokens) : Option (Literal × Tokens) := do
  let t ← take [.lc] ts
  if let some u := take [.rc] t then return (.data [],u)
  if let some u := take [.word "async",.lp,.rp,.lc,.rc,.rc] t then return (.method,u)
  let (fs,u) ← entries entry 3 t
  guard ((fs.map Field.name).Nodup)
  pure (.data fs,u)

def declaration : Tokens → Option (Cmd × Tokens)
  | ⟨.lc,_⟩::ts => do
    let (bs,t) ← entries binding 3 ts
    guard ((bs.map Binding.target).Nodup)
    let (rhs,u) ← literal (←take [.eq] t)
    pure (.unpack bs rhs,u)
  | ts => do
    let (x,t) ← ident ts
    let u ← take [.eq] t
    if let some (n,v) := numberToken u then return (.constant x n,v)
    let (o,v) ← literal u
    pure (.object x o,v)

def term (ts : Tokens) : Option (Term × Tokens) := do
  let (x,t) ← ident ts
  if let some u := take [.dot] t then
    let (f,v) ← ident u
    if let some rest := take [.word "instanceof",.word "Function"] v then return (.function x f,rest)
    if let some rest := take [.dot,.word "name"] v then return (.nameOf x f,rest)
    pure (.field x f,v)
  else pure (.variableRef x,t)

def expect : Tokens → Option (Expect × Tokens)
  | ⟨.word "true",_⟩::ts => some (.truth true,ts)
  | ⟨.word "false",_⟩::ts => some (.truth false,ts)
  | ⟨.number n,_⟩::ts => some (.number n,ts)
  | ⟨.str s,_⟩::ts => some (.text s,ts)
  | _ => none

def command : Tokens → Option (Cmd × Tokens)
  | ⟨.word "let",_⟩::ts => do
    let (cmd,t) ← declaration ts
    pure (cmd,←take [.semi] t)
  | ts => do
    let (e,t) ← term (←take [.word "assert",.dot,.word "sameValue",.lp] ts)
    let (a,u) ← expect (←take [.comma] t)
    pure (.check e a,←take [.rp,.semi] u)

def commands : Nat → Tokens → Option (Block × Tokens)
  | 0,_ => none
  | n+1,ts => do
    let (cmd,t) ← command ts
    if let some u := take [.rc] t then
      let .check .. := cmd | none
      pure ([cmd],u)
    else
      let (rest,u) ← commands n t
      pure (cmd::rest,u)

def parseBlocks : Nat → Tokens → Option Program
  | 0,_ => none
  | _+1,[] => some []
  | n+1,⟨.lc,_⟩::ts => do
    let (b,t) ← commands 32 ts
    pure (b::(←parseBlocks n t))
  | _+1,_ => none

def parse := parseBlocks 33

end JsProof.Test262.SmAsyncProperty
