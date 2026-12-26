import Test262AssignSyntax
import ObjectAssignBox

/-! An isolated Script realm. Callable identities and thrown Test262Error
objects are freshly allocated. Symbol identity is independent of its
description. A dedicated log is observable only through compareArray.
Object literals, wrappers and array sources expose just the ordinary
properties used by this subset. Built-in prototype behavior outside the
fragment is excluded at the key and observation boundaries. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Assignments
open Objects Values

abbrev V := Objects.Value

inductive Callback where
  | empty
  | raise
  | save (name : String) (raises : Bool)
  | append (text : Text)

structure Locals where
  vars : List (String × V) := []
  functions : List (ObjectId × Callback) := []
  symbols : List (SymbolId × Text) := []
  boxes : List (ObjectId × V) := []
  errors : List ObjectId := []
  arrays : List ObjectId := []
  log : Option (List Text) := none
  invalid : Bool := false

abbrev Realm := Heap Locals
def initial : Realm := ⟨[],{}⟩

private def find {A B : Type} [DecidableEq A] (key : A) : List (A × B) → Option B
  | [] => none
  | (k,v) :: tail => if key = k then some v else find key tail

def Realm.load (h : Realm) (name : String) : Option V := find name h.extra.vars
def Realm.boxed (h : Realm) (id : ObjectId) := find id h.extra.boxes
def Realm.label (h : Realm) (id : SymbolId) := find id h.extra.symbols

private def modify (h : Realm) (f : Locals → Locals) : Realm := {h with extra := f h.extra}

def store (h : Realm) (id : String) (v : V) : Realm :=
  modify h fun l => {l with vars := (id,v) :: l.vars}

theorem load_store (h : Realm) (id : String) (v : V) : (store h id v).load id = some v := by
  simp only [Realm.load,store,modify,find,ite_true]

private def invalid (h : Realm) : Outcome Locals V :=
  (.typeError,modify h (fun l => {l with invalid := true}))

private def raised (h : Realm) : Outcome Locals V :=
  let (error,h') := h.allocate {}
  (.throwValue (.object error),modify h' fun l => {l with errors := error :: l.errors})

def callbacks : Calls Locals := fun id _ args h =>
  match find id h.extra.functions, args with
  | some .empty, [] => (.normal .undef,h)
  | some .raise, _ => raised h
  | some (.save name raises), [v] =>
    if (Realm.load h name).isSome then
      let saved := store h name v
      if raises then raised saved else (.normal .undef,saved)
    else invalid h
  | some (.append text), [] =>
    match h.extra.log with
    | none => invalid h
    | some prior => (.normal .undef,modify h fun l => {l with log := some (prior ++ [text])})
  | _, _ => invalid h

private def remember (l : Locals) (id : ObjectId) (v : V) : Locals :=
  {l with boxes := (id,v) :: l.boxes}

def methods := Assign.ordinary callbacks (Assign.freshBox (fun _ => none) remember)

private def makeSymbol (h : Realm) (label : Text) : SymbolId × Realm :=
  let id := h.extra.symbols.length
  (id,modify h fun l => {l with symbols := (id,label) :: l.symbols})

def Atom.eval (h : Realm) : Atom → Option (V × Realm)
  | .constant v => some (.primitive v,h)
  | .named id => (h.load id).map (fun v => (v,h))
  | .symbol label =>
    let (id,h') := makeSymbol h (label.getD [])
    some (.symbol id,h')

def Name.eval (h : Realm) : Name → Option (Key × Realm)
  | .string s => if s = ascii "__proto__" then none else some (.string s,h)
  | .symbol id => do
    let .symbol sym ← h.load id | none
    return (.symbol sym,h)
  | .fresh =>
    let (sym,h') := makeSymbol h []
    some (.symbol sym,h')

private def allocateCallback (h : Realm) (body : Callback) : ObjectId × Realm :=
  let (id,h') := h.allocate {}
  (id,modify h' fun l => {l with functions := (id,body) :: l.functions})

private def accessor (h : Realm) (body : Callback) (getter e c : Bool) : Descriptor × Realm :=
  let (id,h') := allocateCallback h body
  let entry := if getter then Descriptor.accessor (some id) none e c
               else Descriptor.accessor none (some id) e c
  (entry,h')

def Entry.eval (h : Realm) (entry : Entry) : Option (Key × Descriptor × Realm) := do
  let (key,h₁) ← entry.key.eval h
  let e := entry.enumerable
  let c := entry.configurable
  let (d,h₂) ← match entry.member with
    | .data a w => do
      let (v,h₂) ← a.eval h₁
      some (.data v w e c,h₂)
    | .setThrows => some (accessor h₁ .raise false e c)
    | .getThrows => some (accessor h₁ .raise true e c)
    | .getEmpty => some (accessor h₁ .empty true e c)
    | .setVar name raises => some (accessor h₁ (.save name raises) false e c)
    | .getLog text => some (accessor h₁ (.append text) true e c)
  return (key,d,h₂)

def plain (h : Realm) (id : ObjectId) : Bool :=
  (h.boxed id).isNone && !h.extra.arrays.contains id

-- Defining an existing property would require descriptor validation.
-- This profile only creates a fresh property on an extensible object.
def defineFresh (h : Realm) (id : ObjectId) (field : Entry) : Option Realm := do
  let (k,d,h') ← field.eval h
  let o ← h'.node id
  guard (plain h' id && o.extensible && (o.own k).isNone)
  return h'.setNode id (o.put k d)

def Primary.eval (h : Realm) : Primary → Option (V × Realm)
  | .atom a => a.eval h
  | .object field => do
    let (id,h') := h.allocate {}
    match field with
    | none => return (.object id,h')
    | some entry => return (.object id,← defineFresh h' id entry)
  | .singleton a => do
    let (v,h') ← a.eval h
    let (id,h'') := h'.allocate {properties := [
      (Assign.indexKey 0,.fresh v),
      (Assign.lengthKey,.data (.primitive (.number (Number.ofNat 1))) true false false)]}
    return (.object id,modify h'' fun l => {l with arrays := id :: l.arrays})

def Integrity.apply (op : Integrity) (d : Descriptor) : Descriptor :=
  match op, d with
  | .prevent, _ => d
  | .seal, .data v w e _ => .data v w e false
  | .freeze, .data v _ e _ => .data v false e false
  | _, .accessor g s e _ => .accessor g s e false

def secure (op : Integrity) (o : Object) : Object :=
  {o with extensible := false, properties := o.properties.map fun (k,d) => (k,op.apply d)}

theorem secure_accessor (op : Integrity) (g s : Option ObjectId) (e c : Bool) :
    ∃ c', op.apply (.accessor g s e c) = .accessor g s e c' := by
  cases op <;> exact ⟨_,rfl⟩

theorem secure_frozen (v : V) (w e c : Bool) :
    Integrity.freeze.apply (.data v w e c) = .data v false e false := rfl

def Input.eval (h : Realm) : Input → Option (V × Realm)
  | .base p => p.eval h
  | .define p entry => do
    let (.object id,h') ← p.eval h | none
    return (.object id,← defineFresh h' id entry)
  | .restrict mode p => do
    let (.object id,h') ← p.eval h | none
    guard (plain h' id)
    let o ← h'.node id
    return (.object id,h'.setNode id (secure mode o))

private def arguments (h : Realm) : List Input → Option (List V × Realm)
  | [] => some ([],h)
  | first :: rest => do
    let (value,h') ← first.eval h
    let (tail,ready) ← arguments h' rest
    return (value :: tail,ready)

def Assignment.prepare (h : Realm) (a : Assignment) : Option (V × List V × Realm) := do
  let (target,h') ← a.target.eval h
  if let .object i := target then guard (!h'.extra.arrays.contains i)
  let (sources,ready) ← arguments h' a.sources
  return (target,sources,ready)

end JsProof.Test262.Assignments
