import Test262KeyIterationWorld

/-! Closed receiver expressions. Child instances read the new
prototype value from an empty constructor. Arrays retain holes and
boxed strings expose their UTF-16 unit descriptors. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.KeyIteration
open Objects
open Values (Text Datum)
open DescriptorScripts (prototypeKey)

inductive Seed where
  | record (fields : List (Text × Datum))
  | array (items : List (Option Datum))
  | string (value : Text)
  | date
  | child (builder parent : String)
  | fn
  deriving Repr, Lean.ToExpr

def write (h : World) (i : ObjectId) (k : Key) (v : V) : Option World := do
  let (.normal true,t) ← Objects.set invoke h i k v (.object i) h.nodes.length | none
  return t

theorem write_iff {h t : World} {i : ObjectId} {k : Key} {v : V} :
    write h i k v = some t ↔ Objects.Set invoke h i k v (.object i) h.nodes.length
      (.normal true,t) := by
  rw [Objects.set_iff]
  constructor
  · intro ok
    obtain ⟨⟨outcome,_⟩,done,rest⟩ := Assign.bind_some_iff.mp ok
    cases outcome with
    | normal flag => cases flag <;> cases rest;exact done
    | _ => cases rest
  · intro ok
    rw [write,ok]; rfl

def makeFunction (h : World) : ObjectId × World :=
  let (p,t) := h.allocate emptyObject
  let (i,s) := t.allocate { prototype := some functionProto, properties := [(prototypeKey,.data (.object p) true false false)] }
  (i,{s with extra := {s.extra with functions := i::s.extra.functions}})

def objectFields : Object → List (Text × Datum) → Option Object
  | obj,[] => some obj
  | obj,(name,v)::rest => do
    guard (safe name)
    objectFields (obj.put (.string name) (.fresh (.primitive v))) rest

def create (h : World) : Seed → Option (ObjectId × World)
  | .record fields => do return h.allocate (← objectFields emptyObject fields)
  | .array items => do
    let slots := items.map fun item => item.map Objects.Value.primitive
    let (i,t) := h.allocate (← Arrays.literal (some arrayProto) slots)
    return (i,{t with extra := brand i t.extra})
  | .string units => do
    let wrapped ← Assign.wrapper (fun _ => some stringProto) (.primitive (.text units))
    return h.allocate wrapped
  | .date => some (h.allocate {prototype := some dateProto})
  | .child _ parent => do
    let p ← resolve h parent
    let (builder,t) := makeFunction h
    let u ← write t builder prototypeKey (.object p)
    let .object i ← read u builder prototypeKey | none
    return u.allocate {prototype := some i}
  | .fn => some (makeFunction h)

theorem fresh_child {h s : World} {ctor parent : String} {i : ObjectId}
    (ok : create h (.child ctor parent) = some (i,s)) :
    ∃ p builder t u actual, resolve h parent = some p ∧ makeFunction h = (builder,t) ∧
      Objects.Set invoke t builder prototypeKey (.object p) (.object builder) t.nodes.length
        (.normal true,u) ∧
      Objects.Get invoke u builder prototypeKey (.object builder) u.nodes.length
        (.normal (.object actual),u) ∧ s.node i = some {prototype := some actual} := by
  rw [create] at ok
  obtain ⟨p,lookup,tail⟩ := Assign.bind_some_iff.mp ok
  cases made : makeFunction h with
  | mk builder t =>
    rw [made] at tail
    obtain ⟨u,assigned,rest⟩ := Assign.bind_some_iff.mp tail
    obtain ⟨value,got,eq⟩ := Assign.bind_some_iff.mp rest
    cases value with
    | object actual =>
      cases eq
      exact ⟨p,builder,t,u,actual,lookup,rfl,write_iff.mp assigned,
        read_iff.mp got,u.node_allocate _⟩
    | _ => cases eq

end JsProof.Test262.KeyIteration
