import Test262CopyRealm

/-! Literal evaluation and setup. Spread runs a fresh key enumeration at
each source position, so a preceding getter can change a future source.
The observation log records the individual copy traces in source order. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.CopyScripts
open Values Objects

def record (t : Assign.Trace Locals Unit) : Realm :=
  modify t.heap (fun l => {l with traces := l.traces ++ [t.events]})

def copied (h : Realm) (i : ObjectId) (v : V) : Option Realm :=
  (Copy.run methods h i v []).bind fun trace =>
    match trace.result with
    | .normal () => some (record trace)
    | _ => none

-- A data property in an object literal is defined with all flags true.
-- An accessor definition replaces the previous member, clearing its
-- value and writability. This grammar never defines a setter.
def define (h : Realm) (i : ObjectId) (key : Text) : Member → Option Realm
  | .data x => do
    let (v,t) ← x.eval h
    let (.normal true,after) ← Copy.create t i (.string key) v | none
    return after
  | .accessor fn => do
    let (id,t) := install h fn
    let o ← t.node i
    guard (Copy.canCreate o (.string key))
    return t.setNode i (o.put (.string key) (.accessor (some id) none true true))

def Entry.eval (i : ObjectId) (h : Realm) : Entry → Option Realm
  | .define name item => CopyScripts.define h i name item
  | .spread x => do
    let (v,t) ← x.eval h
    copied t i v

def populate (i : ObjectId) (h : Realm) : List Entry → Option Realm
  | [] => some h
  | e :: tail => do
    let t ← e.eval i h
    populate i t tail

def literal (h : Realm) (entries : List Entry) : Option (ObjectId × Realm) := do
  let (id,t) := h.allocate {}
  let after ← populate id t entries
  return (id,after)

-- Explicit defineProperty is confined to an absent property, so omitted
-- descriptor attributes default to false. Existing members of an object
-- literal use the distinct overwrite rule in define.
def Setup.eval (h : Realm) : Setup → Option Realm
  | .flag b => do
    guard h.extra.flag.isNone
    return modify h (fun l => {l with flag := some b})
  | .count n => do
    guard h.extra.count.isNone
    return modify h (fun l => {l with count := some n})
  | .log => do
    guard h.extra.log.isNone
    return modify h (fun l => {l with log := some []})
  | .symbol desc => do
    guard h.extra.symbol.isNone
    let (id,t) := fresh h desc
    return modify t (fun l => {l with symbol := some id})
  | .record name entries => do
    guard (h.lookup name).isNone
    let (id,t) ← literal h entries
    return remember t name id
  | .define name key p => do
    let id ← h.lookup name
    let (k,t) ← key.eval h
    let (d,u) ← p.eval t
    let o ← u.node id
    guard (o.extensible && (o.own k).isNone)
    return u.setNode id (o.put k d)
  | .store name lit => do
    let id ← h.lookup name
    let sym ← h.extra.symbol
    write h id (.symbol sym) lit.eval

def setup (h : Realm) : List Setup → Option Realm
  | [] => some h
  | s :: tail => do
    let next ← s.eval h
    setup next tail

end JsProof.Test262.CopyScripts
