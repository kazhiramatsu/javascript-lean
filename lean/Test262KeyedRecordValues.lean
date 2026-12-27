import Test262KeyedRecordConversion

/-!
A literal record creates its own properties on a fresh plain object.
The fixed class builds its prototype pair through ClassBuild and assigns
the same public fields in its constructor. Neither creation updates the
collection slot registry.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedRecord
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open CompoundAccess (plain)

def make (s : State) (o : Object) (shape : Shape) : Option (V × State) := do
  let (i,h) := s.heap.allocate o
  return (.object i,← fields (s.update h) i shape)

def Made (s : State) (o : Object) (shape : Shape) (v : V) (t : State) :=
  ∃ i h, s.heap.allocate o = (i,h) ∧ Fields (s.update h) i shape t ∧ v = .object i

def eval (s : State) : Expr → Option (V × State)
  | .literal v => do
    let (w,t) ← KeyedTable.value s.data v
    return (w,{s with data := t})
  | .array vs => do
    let (w,t) ← KeyedTable.dense s.data (vs.map Value.primitive)
    return (w,{s with data := t})
  | .collection b init => do
    let (w,t) ← KeyedTable.construct s.data (.direct b) init
    return (w,{s with data := t})
  | .record shape => make s KeyedTable.object shape
  | .construct => do
    let (shape,cls) ← s.classInfo
    KeyedTable.verifyRead s.heap cls.ctor (key "prototype") (.object cls.prototype)
    make s (Boxing.blank cls.prototype) shape

def Evaluated (s : State) (v : V) (z : State) : Expr → Prop
  | .literal x => ∃ t, KeyedTable.value s.data x = some (v,t) ∧ z = {s with data := t}
  | .array vs => ∃ t, KeyedTable.dense s.data (vs.map Value.primitive) = some (v,t) ∧
      z = {s with data := t}
  | .collection b init => ∃ t, KeyedTable.Constructed s.data (.direct b) init v t ∧
      z = {s with data := t}
  | .record shape => Made s KeyedTable.object shape v z
  | .construct => ∃ shape cls, s.classInfo = some (shape,cls) ∧
      ClassBoxed.Data s.heap cls.ctor (key "prototype") (.object cls.prototype) ∧
      Made s (Boxing.blank cls.prototype) shape v z

variable {s t : State} {o : Object} {shape : Shape} {v : V} {e : Expr}

theorem make_iff : make s o shape = some (v,t) ↔ Made s o shape v t := by
  constructor
  · intro ok
    obtain ⟨_,ran,done⟩ := unpack ok
    cases done;exact ⟨_,_,rfl,fields_iff.mp ran,rfl⟩
  · rintro ⟨_,_,allocated,ran,rfl⟩
    unfold make
    rw [allocated]
    exact repack (fields_iff.mpr ran) rfl

theorem eval_iff : eval s e = some (v,t) ↔ Evaluated s v t e := by
  cases e with
  | literal _ | array _ =>
    constructor
    · intro ok
      obtain ⟨⟨_,_⟩,ran,done⟩ := unpack ok
      cases done;exact ⟨_,ran,rfl⟩
    · rintro ⟨_,ran,rfl⟩;exact repack ran rfl
  | collection _ _ =>
    constructor
    · intro ok
      obtain ⟨⟨_,_⟩,ran,done⟩ := unpack ok
      cases done;exact ⟨_,KeyedTable.construct_iff.mp ran,rfl⟩
    · rintro ⟨_,ran,rfl⟩;exact repack (KeyedTable.construct_iff.mpr ran) rfl
  | record _ => exact make_iff
  | construct =>
    constructor
    · intro ok
      obtain ⟨⟨_,_⟩,classInfo,ok⟩ := unpack ok
      obtain ⟨_,read,ok⟩ := unpack ok
      exact ⟨_,_,classInfo,KeyedTable.verify_iff.mp read,make_iff.mp ok⟩
    · rintro ⟨_,_,info,read,made⟩
      exact repack info (repack (KeyedTable.verify_iff.mpr read) (make_iff.mpr made))

theorem Assigned.table {i : ObjectId} {k : Key} (ok : Assigned s i k v t) :
    t.data.tables = s.data.tables := by
  obtain ⟨_,_,rfl⟩ := ok
  rfl

theorem function_table (s : State) {b : Bool} (ok : function s b = (v,t)) :
    t.data.tables = s.data.tables := by
  cases b <;> cases ok <;> rfl

theorem Made.table (ok : Made s o shape v t) : t.data.tables = s.data.tables := by
  obtain ⟨_,_,_,shape,rfl⟩ := ok
  obtain ⟨_,_,_,_,_,_,_,a,b,c,d,e,rfl⟩ := shape
  exact e.table.trans ((function_table _ d).trans
    (c.table.trans ((function_table _ b).trans a.table)))
end JsProof.Test262.KeyedRecord
