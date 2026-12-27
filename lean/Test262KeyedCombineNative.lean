import Test262KeyedCombineScript

/-!
Use the inherited size accessor and both method identities of the
other collection. Only the primitive Set and Map protocol can enter
this branch. A replacement on the receiver has no effect on resolution
of an unrelated argument.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedCombine
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open CompoundAccess (plain)
open KeyedTable (Brand Binding Ctor Initial)

def sizeRead (s : State) (i : ObjectId) : Option V := do
  let t ← s.table i
  guard (decide (Keyed.size t.entries < 2^53))
  KeyedTable.locate s i t.kind .size
  let some ⟨.normal v,_⟩ := Keyed.run s.reg t.kind i t.entries .size | none
  return v

def readNative (s : State) (h : World) (i : ObjectId) (k : Key) :
    Option (Outcome ObjectBox.State V) :=
  if k = Keyed.sizeKey then do
    let v ← sizeRead {s with heap := h} i
    return (.normal v,h)
  else KeyedRecord.readData h i k

def recordOps (s : State) : Keyed.RecordOps ObjectBox.State :=
  {KeyedRecord.ops with read := readNative s}

def resolve (s : State) (c : Call) : Option (ObjectId × ObjectId) := do
  let i ← KeyedTable.bound s c.receiver
  KeyedTable.verifyRead s.heap i (key c.op.method.label) (.object (KeyedRecord.method c.op))
  let j ← KeyedTable.bound s c.other
  return (i,j)

def Resolved (s : State) (c : Call) (i j : ObjectId) :=
  ObjectBox.lookup s.heap c.receiver = some (.object i) ∧
    ClassBoxed.Data s.heap i (key c.op.method.label) (.object (KeyedRecord.method c.op)) ∧
    ObjectBox.lookup s.heap c.other = some (.object j)

structure Native where
  self : Keyed.Table
  other : KeyedTable.Table
  recd : Keyed.Record

def check (t : KeyedTable.Table) (r : Keyed.Record) :=
  t.kind.weak = false ∧ r.has = KeyedTable.fn t.kind .has ∧
    r.keys = KeyedIterator.method t.kind .keys

instance (t : KeyedTable.Table) (r : Keyed.Record) : Decidable (check t r) := by
  unfold check
  infer_instance

def native (s : State) (i j : ObjectId) : Option Native := do
  let some ⟨.set,xs⟩ := s.table i | none
  let t ← s.table j
  let (.normal r,_) ← Keyed.prepare (recordOps s) (KeyedTable.slots s) s.heap (.object i) (.object j)
    | none
  guard (decide (check t r))
  return ⟨xs,t,r⟩

def Prepared (s : State) (i j : ObjectId) (n : Native) :=
  s.table i = some ⟨.set,n.self⟩ ∧ s.table j = some n.other ∧
    Keyed.ReadRecord (recordOps s) s.heap j n.recd s.heap ∧ check n.other n.recd

variable {s : State} {i j : ObjectId} {c : Call} {v : V} {t : KeyedTable.Table}

theorem size_ok (ok : sizeRead s i = some v) :
    ∃ t, s.table i = some t ∧ KeyedTable.Located s i t.kind .size ∧
      Keyed.Executes s.reg t.kind i t.entries .size ⟨.normal v,t.entries⟩ ∧
      v = .primitive (.number (.ofNat (Keyed.size t.entries))) := by
  obtain ⟨t,table,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,get,ok⟩ := unpack ok
  change (match Keyed.run s.reg t.kind i t.entries .size with
    | some ⟨.normal x,_⟩ => some x
    | _ => none) = _ at ok
  rw [Keyed.run] at ok
  cases weak : t.kind.weak <;> rw [weak] at ok <;> cases ok
  exact ⟨t,table,KeyedTable.locate_iff.mp get,.size weak,rfl⟩

theorem resolve_iff : resolve s c = some (i,j) ↔ Resolved s c i j := by
  constructor
  · intro ok
    obtain ⟨_,a,ok⟩ := unpack ok
    obtain ⟨_,read,ok⟩ := unpack ok
    obtain ⟨_,b,done⟩ := unpack ok
    cases done
    exact ⟨KeyedTable.bound_iff.mp a,KeyedTable.verify_iff.mp read,KeyedTable.bound_iff.mp b⟩
  · rintro ⟨a,read,b⟩
    exact repack (KeyedTable.bound_iff.mpr a)
      (repack (KeyedTable.verify_iff.mpr read) (repack (KeyedTable.bound_iff.mpr b) rfl))
end JsProof.Test262.KeyedCombine
