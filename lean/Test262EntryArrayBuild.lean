import Test262EntryArrayData

set_option backward.match.sparseCases false
namespace JsProof.Test262.EntryArray
open Objects
open Values (Text)
open Assignments (ascii)

def empty : Object := {prototype := some root}

def objectRoot : Init → Option Object
  | .poison k => Properties.define {} (.string k)
      (.full (.accessor (some forbidden) (some forbidden) false false))
  | _ => some {}

def arrays := empty.put (.symbol iteratorSymbol) (.data (.object valuesId) true false true)
def iterators := empty.put Keyed.Constructor.nextKey (.data (.object nextId) true false true)
def api := empty.put apiKey (.data (.object apiId) true false true)
def namedKey := empty.put (.symbol conversionSymbol) (.fresh (.object converter))

def seed (init : Init) : Option Store := do
  let parent ← objectRoot init
  return ⟨[parent,arrays,iterators,empty,empty,empty,namedKey,empty,empty,empty,api],{}⟩

theorem installed (k : Text) (ok : objectRoot (.poison k) = some parent) :
    parent.own (.string k) = some (.accessor (some forbidden) (some forbidden) false false) := by
  have applied := (Properties.create_iff (o := {}) (k := .string k) rfl).mp ok
  rw [← applied.2.2,Properties.full_complete]
  exact Object.own_put ..

def make (h : Store) : Entry → Option (V × Store)
  | .pair key value => do
    let pair ← Arrays.literal (some arrayProto) [some key,some value]
    return (.object h.nodes.length,(h.allocate pair).2)
  | .wrapped text => do
    let box ← Assign.wrapper (fun _ => some stringProto) (.primitive (.text text))
    return (.object h.nodes.length,(h.allocate box).2)
  | .primitive text => some (.primitive (.text text),h)

def entries (h : Store) : List Entry → Option (Arrays.Slots × Store)
  | [] => some ([],h)
  | item::rest => do
    let (v,t) ← make h item
    let (more,u) ← entries t rest
    return (some v :: more,u)

def source (init : Init) (xs : List Entry) : Option (ObjectId × Store) := do
  let h ← seed init
  let (slots,t) ← entries h xs
  let batch ← Arrays.literal (some arrayProto) slots
  return t.allocate batch

theorem source_fresh (built : source init xs = some (i,h)) :
    ∃ start items t o, seed init = some start ∧ entries start xs = some (items,t) ∧
      Arrays.literal (some arrayProto) items = some o ∧ t.node i = none ∧ h.node i = some o := by
  obtain ⟨start,beginning,more⟩ := Assign.bind_some_iff.mp built
  obtain ⟨⟨items,t⟩,made,last⟩ := Assign.bind_some_iff.mp more
  obtain ⟨o,array,done⟩ := Assign.bind_some_iff.mp last
  cases done
  exact ⟨start,items,t,o,beginning,made,array,t.allocate_fresh o,t.node_allocate _⟩

theorem primitive_entry (h : Store) (s : Text) :
    make h (.primitive s) = some (.primitive (.text s),h) := rfl

end JsProof.Test262.EntryArray
