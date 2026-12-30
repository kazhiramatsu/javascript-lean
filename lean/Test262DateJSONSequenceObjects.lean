import Test262DateJSONSequenceStringify

/-! Object literals allocate distinct closure and prototype identities in source order. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DateJSONSequence
open Objects Objects.Dates
open Values (Number Text Datum)
open GeneratorMeta (key V str flag num ascii)
open Dates.CallNow (Reading)

inductive Field where
  | value
  | string
  | iso
  deriving Lean.ToExpr

def Field.name : Field → Key
  | .value => key "valueOf"
  | .string => key "toString"
  | .iso => key "toISOString"

inductive Init where
  | literal (d : Datum)
  | ordinary (notify : Bool) (answer : Return)
  | getter (body : Code)
  deriving Lean.ToExpr

abbrev Members := List (Field × Init)

def empty : Object := {prototype:=some 7}

def callback (i : ObjectId) :=
  funObject.put (key "prototype") (.data (.object (i+1)) true false false)

def instanceProto (i : ObjectId) :=
  empty.put (key "constructor") (.data (.object i) true false true)

def register (h : H) (i : ObjectId) (code : Code) : H :=
  {h with extra:={h.extra with methods:=(i,code)::h.extra.methods}}

def closure (h : H) (notify : Bool) (answer : Return) :=
  let i := h.nodes.length
  let m := (h.allocate (callback i)).2
  register (m.allocate (instanceProto i)).2 i (.method notify answer)

def descriptor (h : H) : Init → Descriptor × H
  | .literal d => (.fresh (.primitive d),h)
  | .ordinary notify a => (.fresh (.object h.nodes.length),closure h notify a)
  | .getter c => (.accessor (some h.nodes.length) none true true,
      register (h.allocate funObject).2 h.nodes.length c)

theorem closure_fresh (h : H) (notify : Bool) (a : Return) :
    let i := h.nodes.length
    let t := closure h notify a
    h.node i = none ∧ t.node i = some (callback i) ∧
    t.node (i+1) = some (instanceProto i) ∧
    DateJSONCall.find i t.extra.methods = some (.method notify a) := by
  let i := h.nodes.length
  have size : (h.allocate (callback i)).2.nodes.length = i+1 := by
    change (h.nodes ++ [_]).length = _
    rw [List.length_append]
    rfl
  refine ⟨h.allocate_fresh (callback i),Heap.allocate_preserves (h.node_allocate _) _,
    ?_,DateJSONCall.found _ _ _⟩
  have slot := (h.allocate (callback i)).2.node_allocate (instanceProto i)
  change Heap.node _ (h.allocate (callback i)).2.nodes.length = _ at slot
  rw [size] at slot
  exact slot

def fill (i : ObjectId) : Members → H → Option H
  | [],h => some h
  | (k,v)::xs,h => do
    let (d,m) := descriptor h v
    let ob ← m.node i
    guard (ob.own k.name).isNone
    fill i xs (m.setNode i (ob.put k.name d))

inductive Filled (i : ObjectId) : Members → H → H → Prop where
  | nil : Filled i [] h h
  | put {h m : H} {k : Field} {ob : Object} :
      descriptor h v = (d,m) → m.node i = some ob → ob.own k.name = none →
      (m.setNode i (ob.put k.name d)).node i = some (ob.put k.name d) →
      (ob.put k.name d).own k.name = some d →
      Filled i xs (m.setNode i (ob.put k.name d)) t →
      Filled i ((k,v)::xs) h t

theorem filled {i xs h t} (ok : fill i xs h = some t) : Filled i xs h t := by
  induction xs generalizing h with
  | nil => cases ok; exact .nil
  | cons head xs ih =>
    obtain ⟨k,v⟩ := head
    rw [fill] at ok
    cases hd : descriptor h v with
    | mk d m =>
      rw [hd] at ok
      obtain ⟨ob,node,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨none,tail⟩ := DescriptorScripts.guard_then.mp rest
      exact .put hd node (Option.isNone_iff_eq_none.mp none)
        (Heap.node_setNode node _) (Object.own_put _ _ _) (ih tail)

def build (h : H) (xs : Members) :=
  fill h.nodes.length xs (h.allocate empty).2

theorem built {h xs t} (ok : build h xs = some t) :
    h.node h.nodes.length = none ∧
    (h.allocate empty).2.node h.nodes.length = some empty ∧
    Filled h.nodes.length xs (h.allocate empty).2 t :=
  ⟨h.allocate_fresh empty,h.node_allocate empty,filled ok⟩

end JsProof.Test262.DateJSONSequence
