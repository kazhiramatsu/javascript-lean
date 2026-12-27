import Test262KeyedTableStream

/-!
The default derived constructor passes the original argument list and
the child as NewTarget. No class in this fragment has instance elements
or a constructor body. The public allocation and the internal table are
separate projections of the same construction. No user code can observe
the interval in which the built-in adder populates the table.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedTable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Keyed (Method)

structure Route where
  kind : Brand
  child : Option ObjectId

def resolve (s : State) : Ctor → Option Route
  | .direct b => some ⟨b,none⟩
  | .derived x => do
    let (d,cls) ← s.cls
    guard (decide (d.name = x))
    return ⟨d.kind,some cls.ctor⟩

def allocate : ClassDefault.Build := fun h _ target => do
  let .object p ← ObjectBox.read h target (key "prototype") | none
  return h.allocate (Boxing.blank p)

def Allocated (h : World) (target id : ObjectId) (t : World) :=
  ∃ p, ClassBoxed.Data h target (key "prototype") (.object p) ∧
    h.allocate (Boxing.blank p) = (id,t)

def build (r : Route) (s : State) (src : Source) : Option (ObjectId × World) :=
  match r.child with
  | none => allocate s.heap src.args (ctor r.kind)
  | some c => ClassDefault.defaultBuild c (ctor r.kind) allocate s.heap src.args c

def Built (r : Route) (s : State) (src : Source) (id : ObjectId) (t : World) :=
  match r.child with
  | none => Allocated s.heap (ctor r.kind) id t
  | some c => ClassDefault.Delivered c (ctor r.kind) allocate .default s.heap src.args c id t

def construct (s : State) (c : Ctor) (items : Initial) : Option (V × State) := do
  let r ← resolve s c
  let (src,t) ← input s items
  let (id,h) ← build r t src
  let u := {t with heap := h}
  let xs ← fill u r.kind id src
  return (.object id,u.save id r.kind xs)

def Constructed (s : State) (c : Ctor) (items : Initial) (v : V) (z : State) :=
  ∃ r src t id h xs, resolve s c = some r ∧ input s items = some (src,t) ∧
    Built r t src id h ∧ Filled {t with heap := h} r.kind id xs src ∧
    v = .object id ∧ z = State.save {t with heap := h} id r.kind xs

def base (s : State) : Base → Option (V × State)
  | .construct c items => construct s c items
  | .leaf e => value s e

def Started (s : State) (v : V) (t : State) : Base → Prop
  | .construct c items => Constructed s c items v t
  | .leaf e => value s e = some (v,t)

variable {s t z : State} {h w : World} {args : List V} {target id : ObjectId}
  {r : Route} {src : Source} {c : Ctor} {items : Initial} {v : V} {e : Base}

theorem allocate_iff : allocate h args target = some (id,w) ↔ Allocated h target id w := by
  constructor
  · intro ok
    obtain ⟨v,read,done⟩ := unpack ok
    cases v with
    | object p => exact ⟨_,ClassBoxed.data_iff.mp read,Option.some.inj done⟩
    | _ => cases done
  · rintro ⟨_,read,made⟩
    exact repack read.1 (congrArg some made)

theorem build_iff : build r s src = some (id,h) ↔ Built r s src id h := by
  unfold build Built
  cases r.child with
  | none => exact allocate_iff
  | some _ => exact ClassDefault.default_iff

theorem Built.allocated (ok : Built r s src id h) :
    Allocated s.heap (r.child.getD (ctor r.kind)) id h := by
  unfold Built at ok
  cases eq : r.child <;> rw [eq] at ok
  case none => exact ok
  case some c =>
    obtain ⟨_,_,_,made⟩ := ok
    exact allocate_iff.mp made

theorem Built.fresh (ok : Built r s src id h) :
    s.heap.node id = none ∧ ∃ p, h.node id = some (Boxing.blank p) := by
  obtain ⟨p,_,made⟩ := ok.allocated
  cases made
  exact ⟨Heap.allocate_fresh s.heap (Boxing.blank p),_,Heap.node_allocate _ _⟩

theorem construct_iff :
    construct s c items = some (v,t) ↔ Constructed s c items v t := by
  constructor
  · intro ok
    obtain ⟨_,route,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,args,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,built,ok⟩ := unpack ok
    obtain ⟨_,filled,done⟩ := unpack ok
    cases done
    exact ⟨_,_,_,_,_,_,route,args,build_iff.mp built,fill_iff.mp filled,rfl,rfl⟩
  · rintro ⟨_,_,_,_,_,_,route,args,built,filled,rfl,rfl⟩
    exact repack route (repack args (repack (build_iff.mpr built)
      (repack (fill_iff.mpr filled) rfl)))

theorem Constructed.valid (ok : Constructed s c items v t) :
    ∃ i b xs, v = .object i ∧ t.table i = some ⟨b,xs⟩ ∧ Keyed.Valid t.reg b xs := by
  obtain ⟨_,_,_,_,_,_,_,_,_,filled,rfl,rfl⟩ := ok
  exact ⟨_,_,_,rfl,saved _ _ _ _,filled.valid⟩

theorem base_iff : base s e = some (v,t) ↔ Started s v t e := by
  cases e with
  | leaf _ => exact Iff.rfl
  | construct _ _ => exact construct_iff
end JsProof.Test262.KeyedTable
