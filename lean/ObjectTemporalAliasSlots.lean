import ObjectTemporalAlias

/-!
Calendar state is attached to the same fresh object as the date or
instant. The world already stores the ISO data. A parallel table records
the calendar slot and preserves every prior live slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Objects.Temporal.Alias
open Values (Text)

inductive Data where
  | date (d : Date)
  | dateTime (d : Date) (t : Time)
  | monthDay (d : Date)
  | yearMonth (d : Date)
  | zoned (ns : Int)
  deriving DecidableEq, Repr, Lean.ToExpr

def Data.payload : Data → Payload
  | .date d => .date d
  | .dateTime d t => .dateTime d t
  | .monthDay d => .monthDay d
  | .yearMonth d => .yearMonth d
  | .zoned ns => .zonedUTC ns

def extract : Payload → Option Data
  | .date d => some (.date d)
  | .dateTime d t => some (.dateTime d t)
  | .monthDay d => some (.monthDay d)
  | .yearMonth d => some (.yearMonth d)
  | .zonedUTC ns => some (.zoned ns)
  | _ => none

theorem extracted {p : Payload} {d : Data} (ok : extract p = some d) :
    d.payload = p := by cases p <;> cases ok <;> rfl

structure Cell where
  data : Data
  calendar : Id
  deriving DecidableEq, Repr, Lean.ToExpr

def Cell.family (x : Cell) := x.data.payload.family
def Cell.valid (x : Cell) := x.data.payload.valid

structure State (S : Type) where
  world : World S
  ids : ObjectId → Option Id

variable {S : Type} {w u t : State S}
def Extend (w t : State S) : Prop :=
  w.world.extendsHeap t.world ∧ ∀ i o, w.world.heap.node i = some o → t.ids i = w.ids i

theorem Extend.refl (w : State S) : Extend w w := ⟨w.world.unchanged,fun _ _ _ => rfl⟩

theorem Extend.trans (a : Extend w u) (b : Extend u t) : Extend w t := by
  refine ⟨World.append a.1 b.1,?_⟩
  intro i o h
  exact (b.2 i o (a.1.2 i o h).1).trans (a.2 i o h)

abbrev Prototypes := Family → ObjectId

structure Holds (p : Prototypes) (w : State S) (i : ObjectId) (x : Cell) : Prop where
  node : w.world.heap.node i = some {prototype := some (p x.family)}
  slot : w.world.internal i = some x.data.payload
  id : w.ids i = some x.calendar
  brand : w.world.slots i x.family = true

variable {p : Prototypes} {i : ObjectId} {x : Cell}

theorem Holds.keep (h : Holds p w i x) (ex : Extend w t) : Holds p t i x := by
  obtain ⟨node,slot⟩ := ex.1.2 _ _ h.node
  refine ⟨node,slot.trans h.slot,(ex.2 _ _ h.node).trans h.id,?_⟩
  rw [World.slots,slot]
  exact h.brand

theorem Holds.enter (h : Holds p w i x) (args : List Value)
    (next : ObjectId → List Value → Heap S → Option (Outcome S Unit)) :
    Temporal.enter w.world.slots (.require x.family) (.object i) args w.world.heap next =
      next i args w.world.heap := accepted h.brand _ _ _

structure Created (p : Prototypes) (w : State S) (x : Cell) (i : ObjectId) (t : State S)
    : Prop extends Holds p t i x where
  iso : World.Created w.world p x.data.payload i t.world
  keeps : Extend w t

theorem create (p : Prototypes) (w : State S) (valid : x.valid = true) :
    ∃ i t, Created p w x i t := by
  obtain ⟨j,v,_,made⟩ := World.created w.world p valid
  let s : State S := ⟨v,fun k => if k = j then some x.calendar else w.ids k⟩
  obtain ⟨_,fresh,node,slot,brand,others,ex⟩ := made
  refine ⟨j,s,⟨node,slot,ite_eq_left rfl,brand⟩,
    ⟨valid,fresh,node,slot,brand,others,ex⟩,ex,?_⟩
  · intro k o h
    have diff : k ≠ j := by
      intro eq
      rw [eq,fresh] at h
      contradiction
    exact ite_eq_right diff

end JsProof.Objects.Temporal.Alias
