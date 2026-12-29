import Test262IteratorLiveBody

/-! Method identity is the freshly allocated function id, independent
of its body. Overwriting a property preserves the old registration
for any iterator record that already captured it. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorLive
open Objects
open IteratorTrace (Cell Memory Response root stuck)
open IteratorPlan (hidden)
open IteratorShape (ordinaryFunction)
open IteratorFrom (property initial)
open GeneratorMeta (V guarded)
open Assignment.Closing (Hooks)
open Iteration.Helper (Request)
open Iteration.From (Handle)

abbrev Table := List (ObjectId × Body)

def call (i : ObjectId) (table : Table) : Calls Cell := fun fn self args h =>
  match table.lookup fn with
  | none => stuck h
  | some b => (invoke i b self args h).getD (stuck h)

def hooks (i : ObjectId) (table : Table) : Hooks Cell :=
  ⟨call i table,fun _ fn => (table.lookup fn).isSome⟩

theorem called {i table fn self args h}
    (valid : (IteratorTrace.data (call i table fn self args h).2).invalid = false) :
    ∃ b, table.lookup fn = some b ∧ invoke i b self args h = some (call i table fn self args h) := by
  unfold call at valid ⊢
  cases entry : table.lookup fn with
  | none => rw [entry] at valid; cases valid
  | some b =>
    rw [entry] at valid
    refine ⟨b,rfl,?_⟩
    dsimp only at valid ⊢
    cases ran : invoke i b self args h with
    | none => rw [ran] at valid; cases valid
    | some result => rfl

structure Definition where
  isClass : Bool
  next : Body
  leave : Option Body := none
  deriving Repr, Lean.ToExpr

structure Setup where
  heap : Memory
  receiver : ObjectId
  table : Table

def method (isClass : Bool) (h : Memory) (owner : ObjectId) (table : Table)
    (q : Request) (b : Body) : Option (Memory × Table) := do
  let object ← h.node owner
  let (fn,t) := h.allocate ordinaryFunction
  let d := if isClass then hidden fn else Descriptor.fresh (.object fn)
  return (t.setNode owner (object.put (property q) d),(fn,b) :: table)

def methods (spec : Definition) (h : Memory) (owner : ObjectId) : Option (Memory × Table) := do
  let (t,fs) ← method spec.isClass h owner [] .next spec.next
  match spec.leave with
  | none => return (t,fs)
  | some b => method spec.isClass t owner fs .leave b

def setup (spec : Definition) : Option Setup := do
  if spec.isClass then
    let (cls,h) ← IteratorAdapt.defineClass initial false
    let proto ← IteratorShape.readPrototype h cls
    let (t,table) ← methods spec h proto
    let (i,u) ← IteratorAdapt.instantiate t cls false
    return ⟨u,i,table⟩
  else
    let (i,h) := initial.allocate {prototype := some root}
    let (t,table) ← methods spec h i
    return ⟨t,i,table⟩

structure State extends Setup where
  handle : Handle

def capture (s : Setup) (_this : V) : Option State := do
  let (.normal w,t) ← IteratorAdapt.convert (hooks s.receiver s.table) s.heap (.object s.receiver)
    | none
  guard w.slot.isSome
  return ⟨{s with heap := t},w⟩

theorem independent (s : Setup) (x y : V) : capture s x = capture s y := rfl

def Captured (s : Setup) (z : State) :=
  IteratorAdapt.Converted (hooks s.receiver s.table) s.heap (.object s.receiver)
    (.normal z.handle,z.heap) ∧ z.handle.slot.isSome = true ∧ z.receiver = s.receiver ∧
    z.table = s.table

theorem captured {s self z} (ok : capture s self = some z) : Captured s z := by
  obtain ⟨⟨status,t⟩,converted,rest⟩ := Assign.bind_some_iff.mp ok
  cases status with
  | normal w =>
    obtain ⟨_,present,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    exact ⟨IteratorAdapt.converted converted,guarded present,rfl,rfl⟩
  | _ => cases rest

def allocate (s : State) : Option Body → V × Memory × Table
  | none => (.primitive .null,s.heap,s.table)
  | some b =>
    let (fn,h) := s.heap.allocate ordinaryFunction
    (.object fn,h,(fn,b)::s.table)

def replace (s : State) (q : Request) (b : Option Body) : Option State := do
  let (v,h,table) := allocate s b
  let t ← write h s.receiver (property q) v
  return {s with heap := t,table := table}

def Replaced (s : State) (q : Request) (b : Option Body) (t : State) :=
  ∃ v h, allocate s b = (v,h,t.table) ∧
    Objects.Set IteratorTrace.call h s.receiver (property q) v (.object s.receiver) h.nodes.length
      (.normal true,t.heap) ∧ s.receiver = t.receiver ∧ s.handle = t.handle

theorem replaced {s q b t} (ok : replace s q b = some t) : Replaced s q b t := by
  unfold replace at ok
  cases made : allocate s b with
  | mk v pair =>
    obtain ⟨h,table⟩ := pair
    rw [made] at ok
    obtain ⟨z,put,eq⟩ := Assign.bind_some_iff.mp ok
    cases eq
    exact ⟨v,h,made,written put,rfl,rfl⟩

end JsProof.Test262.IteratorLive
