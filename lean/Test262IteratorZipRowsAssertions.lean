import Test262IteratorZipRowsRead

/-!
Track exactly the iteration count, variable identities and arguments
of sameValue, notSameValue and compareArray assertions. Read the
getter transcript independently of the mutation bodies.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipRows
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)


namespace Read
open IteratorZip.Read (same compare endCheck endObj decl initLog body push closePush nonLine
  natural bool staticMethod)
open KeyedTable.Read (Reader take label word text Atom)
open IteratorStream.Read (list commaList)

def resultKey (sym : Bool) : Reader Key := fun t => do
  if sym then
    if let some u := take [.word "symbolA"] t then return (symbolKey,u)
  let (s,t) ← text t
  return (.string s,t)

def field (sym : Bool) : Reader Key := fun t => do
  if let some u := take [.dot] t then name u
  else
    guard sym
    return (symbolKey,← take [.lb,.word "symbolA",.rb] t)

def row (direct : Bool) : Reader Nat := fun t => do
  if direct then
    let (name,t) ← word t
    let t ← take [.dot,.word "value"] t
    match name with
    | "first" => return (0,t)
    | "second" => return (1,t)
    | "third" => return (2,t)
    | _ => none
  else
    let (n,t) ← natural (← take [.word "result",.lb] t)
    return (n,← take [.rb] t)

def compareRows (sc : Scope) (direct : Bool) : Reader Check := fun t => do
  let t ← compare t
  if let some u := take [.word "log",.comma] t then
    guard sc.logged
    let (trace,u) ← list text u
    return (.trace trace,← endCheck u)
  if let some u := take [.word "Object",.dot,.word "values",.lp] t then
    let (i,u) ← row direct u
    let (vs,u) ← list literal (← take [.rp,.comma] u)
    return (.values i vs false,← endCheck u)
  if let some (i,u) := row direct t then
    let (vs,u) ← list literal (← take [.comma] u)
    return (.values i vs true,← endCheck u)
  let (own,t) ← (do
    if let some u := take [.word "Object",.dot,.word "keys",.lp] t then return (false,u)
    return (true,← take [.word "Reflect",.dot,.word "ownKeys",.lp] t))
  let (i,t) ← row direct t
  let (keys,t) ← list (resultKey sc.sym) (← take [.rp,.comma] t)
  return (.keys i keys own,← endCheck t)

def allRows (sc : Scope) : Reader Check := fun t => do
  let t ← take [.word "result",.dot,.word "forEach",.lp,.word "function",.lp,.word "object",
    .rp,.lc] t
  let (keys,t) ← list (resultKey sc.sym) (← take [.word "Object",.dot,.word "keys",.lp,
    .word "object",.rp,.comma] (← compare t))
  return (.allKeys keys,← take [.rc,.rp,.semi] (← endCheck t))

def check (sc : Scope) (direct : Bool) : Reader Check := fun t => do
  if let some u := same t then
    if !direct then
      if let some v := take [.word "result",.dot,.word "length",.comma] u then
        let (n,v) ← natural v
        return (.length n,← endCheck v)
    let (i,u) ← row direct u
    let (k,u) ← field sc.sym u
    let (v,u) ← literal (← take [.comma] u)
    return (.field i k v,← endCheck u)
  if let some u := take [.word "assert",.dot,.word "notSameValue",.lp] t then
    let (i,u) ← row direct u
    let (j,u) ← row direct (← take [.comma] u)
    return (.distinct i j,← endCheck u)
  if !direct then
    if let some v := allRows sc t then return v
  compareRows sc direct t

def checks (read : Reader Check) : Nat → Tokens → Option (List Check)
  | _, [] => some []
  | 0, _ => none
  | n+1,t => do
    let (c,t) ← read t
    return c :: (← checks read n t)

def requested (s : String) (t : Tokens) : Option Tokens := do
  let u ← take [.word "it",.dot,.word "next",.lp,.rp,.semi] (← decl s t)
  endCheck (← take [.word s,.dot,.word "done",.comma,.word "false"] (← same u))

def exhausted (t : Tokens) : Option Tokens := do
  endCheck (← take [.word "it",.dot,.word "next",.lp,.rp,.dot,.word "done",.comma,.word "true"]
    (← same t))

def present : Reader Check := fun t => do
  let (s,t) ← text (← same t)
  let (seen,t) ← bool (← take [.word "in",.word "results",.comma] t)
  return (.contains 0 (.string s) seen,← endCheck t)

def membership : Nat → Tokens → Option (List Check)
  | 0, _ => none
  | n+1,t => do
    if let some [] := exhausted t then return []
    let (c,t) ← present t
    return c :: (← membership n t)

end Read
end JsProof.Test262.IteratorZipRows
