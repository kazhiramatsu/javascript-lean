import Test262KeyedConstructorBuild

/-!
Each factory call allocates fresh methods and a distinct iterator. Each
explicit throw allocates an object tagged with its exception constructor.
Returning undefined from return still updates the counter. A second pull
on the deliberately unbounded iterator cannot validate a throw.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedConstructor
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable (Brand Leaf)

open Keyed.Constructor (Context nextKey doneKey valueKey Origin)
open Assignment.Closing (returnKey)

structure Agent where
  iterator : ObjectId
  next : ObjectId
  closer : Option ObjectId
  body : Next
  finish : OnReturn

structure Registers where
  symbols : Symbols.Pool
  current : Option V := none
  cursor : Option Agent := none
  valueGetter : Option Access := none
  errors : List (ObjectId × ErrorName) := []
  count : Nat := 0
  pulls : Nat := 0
  closes : Nat := 0
  live : Keyed.Table := []
  invalid : Bool := false

abbrev Memory := Heap Registers
abbrev Response := Outcome Registers V

def stuck (h : Memory) : Response := (.throwValue .undef,{h with extra := {h.extra with invalid := true}})

def raise (h : Memory) (e : ErrorName) : Response :=
  let (i,t) := h.allocate KeyedTable.object
  (.throwValue (.object i),{t with extra := {t.extra with errors := (i,e)::t.extra.errors}})

def restore (h : Memory) : KeyedTable.State :=
  {heap := ⟨h.nodes,{}⟩,symbols := h.extra.symbols}

def produce (h : Memory) (x : Leaf) : Option (V × Memory) := do
  let (v,t) ← KeyedTable.value (restore h) x
  return (v,⟨t.heap.nodes,{h.extra with symbols := t.symbols}⟩)

def attach (h : Memory) (o : Object) : OnReturn → Object × Option ObjectId × Memory
  | .missing => (o,none,h)
  | _ =>
    let (f,t) := h.allocate (ObjectBox.functionObject 0)
    (o.put returnKey (.fresh (.object f)),some f,t)

def openIterator (h : Memory) (body : Next) (finish : OnReturn) : Response :=
  let (fn,t) := h.allocate (ObjectBox.functionObject 0)
  let o := KeyedTable.object.put nextKey (.fresh (.object fn))
  let (o,closer,u) := attach t o finish
  let (id,w) := u.allocate o
  let cursor : Agent := ⟨id,fn,closer,body,finish⟩
  (.normal (.object id),{w with extra := {w.extra with cursor := some cursor}})

def resultObject (d : Descriptor) :=
  (KeyedTable.object.put valueKey d).put doneKey (.fresh (flag false))

def deliver (h : Memory) (v : V) : Response :=
  let (id,t) := h.allocate (resultObject (.fresh v))
  (.normal (.object id),t)

def delayed (h : Memory) (e : ErrorName) : Response :=
  let (fn,t) := h.allocate (ObjectBox.functionObject 0)
  let (id,u) := t.allocate (resultObject (getter fn))
  (.normal (.object id),{u with extra := {u.extra with valueGetter := some ⟨id,fn,e⟩}})

def yieldNext (s : Scope) (h : Memory) : Next → Response
  | .fail e => raise h e
  | .getter e => delayed h e
  | .now x =>
    match produce h x with
    | none => stuck h
    | some (v,t) => deliver t v
  | .variableItem => match h.extra.current with
    | none => stuck h
    | some v => deliver h v
  | .pair => match s.pair with
    | none => stuck h
    | some a => deliver h (.object a.item)

def pull (s : Scope) (h : Memory) (body : Next) : Response :=
  if h.extra.pulls = 0 then yieldNext s {h with extra := {h.extra with pulls := 1}} body
  else stuck h

def onClose (h : Memory) : OnReturn → Response
  | .missing => stuck h
  | .fail e => raise h e
  | .count => (.normal .undef,{h with extra := {h.extra with count := h.extra.count+1}})

def finish (h : Memory) (what : OnReturn) : Response :=
  onClose {h with extra := {h.extra with closes := h.extra.closes+1}} what

theorem counter (h : Memory) :
    (finish h .count).1 = .normal .undef ∧
    (finish h .count).2.extra.count = h.extra.count+1 ∧
    (finish h .count).2.extra.closes = h.extra.closes+1 := ⟨rfl,rfl,rfl⟩

theorem raised (h : Memory) (e : ErrorName) :
    ∃ i, h.node i = none ∧ (raise h e).1 = .throwValue (.object i) ∧
      (raise h e).2.extra.errors = (i,e)::h.extra.errors :=
  ⟨_,Heap.allocate_fresh h KeyedTable.object,rfl,rfl⟩

theorem secondPull (s : Scope) (h : Memory) (body : Next) (prior : h.extra.pulls ≠ 0) :
    (pull s h body).2.extra.invalid = true := by rw [pull,ite_eq_right prior];rfl
end JsProof.Test262.KeyedConstructor
