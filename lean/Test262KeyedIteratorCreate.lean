import Test262KeyedIteratorRealm

/-!
The iterator stores an object identity and an index. It holds neither
a copy of the entries nor a reference to a lexical variable. Rebinding
a collection variable cannot divert an existing iterator.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedIterator
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed (Cursor Scan Entry)
open KeyedTable (Brand Binding Leaf)
open ObjectBox (World)

def allocate (s : State) (iter : Iterator) (x : String) : State :=
  let (id,h) := s.data.heap.allocate (Boxing.blank (iterProto iter.kind))
  let data := KeyedTable.assign {s.data with heap := h} .mutableVar x (.object id)
  (State.store {s with data := data} id iter)

def make (s : State) (x coll : String) (v : View) : Option State := do
  guard (KeyedTable.writable s.data .mutableVar x)
  let id ← KeyedTable.bound s.data coll
  let table ← s.data.table id
  guard (decide (table.kind.weak = false))
  KeyedTable.verifyRead s.data.heap id (key v.label) (.object (method table.kind v))
  return allocate s ⟨id,table.kind,canonicalView table.kind v,.openAt 0⟩ x

def Created (s : State) (x coll : String) (v : View) (z : State) :=
  KeyedTable.writable s.data .mutableVar x = true ∧
  ∃ id table, ObjectBox.lookup s.data.heap coll = some (.object id) ∧
    s.data.table id = some table ∧ table.kind.weak = false ∧
    ClassBoxed.Data s.data.heap id (key v.label) (.object (method table.kind v)) ∧
    z = allocate s ⟨id,table.kind,canonicalView table.kind v,.openAt 0⟩ x

def binding (s : KeyedTable.State) (v : V) : Option (Binding × String) → Option KeyedTable.State
  | none => some s
  | some (b,x) => do
    guard (KeyedTable.writable s b x)
    return KeyedTable.assign s b x v

def payload (s : KeyedTable.State) (iter : Iterator) (e : Entry) : Option (V × KeyedTable.State) :=
  match iter.view with
  | .keys => some (e.key,s)
  | .values => some (e.value,s)
  | .entries => KeyedTable.dense s [e.key,e.value]

def Payload (s : KeyedTable.State) (iter : Iterator) (e : Entry) (v : V) (t : KeyedTable.State) :=
  match iter.view with
  | .keys => v = e.key ∧ t = s
  | .values => v = e.value ∧ t = s
  | .entries => KeyedTable.dense s [e.key,e.value] = some (v,t)

def pack (s : KeyedTable.State) (iter : Iterator) : Scan → Option (V × KeyedTable.State)
  | .done => some (result s .undef true)
  | .yield e _ => do
    let (v,t) ← payload s iter e
    return result t v false

def Packed (s : KeyedTable.State) (iter : Iterator) (v : V) (z : KeyedTable.State) : Scan → Prop
  | .done => result s .undef true = (v,z)
  | .yield e _ => ∃ w t, Payload s iter e w t ∧ result t w false = (v,z)

variable {s z : State} {a b : KeyedTable.State} {x coll : String} {v : View} {iter : Iterator}
  {e : Entry} {w : V} {scan : Scan}

theorem make_iff : make s x coll v = some z ↔ Created s x coll v z := by
  constructor
  · intro ok
    obtain ⟨_,write,ok⟩ := unpack ok
    obtain ⟨_,id,ok⟩ := unpack ok
    obtain ⟨_,table,ok⟩ := unpack ok
    obtain ⟨_,strong,ok⟩ := unpack ok
    obtain ⟨_,read,done⟩ := unpack ok
    cases done
    exact ⟨guarded write,_,_,KeyedTable.bound_iff.mp id,table,of_decide_eq_true (guarded strong),
      KeyedTable.verify_iff.mp read,rfl⟩
  · rintro ⟨write,_,_,id,table,strong,read,rfl⟩
    exact repack (x := ()) (by rw [write];rfl) (repack (KeyedTable.bound_iff.mpr id)
      (repack table (repack (x := ()) (by rw [decide_eq_true strong];rfl)
        (repack (KeyedTable.verify_iff.mpr read) rfl))))

theorem allocated (s : State) (it : Iterator) (x : String) :
    ∃ i, s.data.heap.node i = none ∧
      (allocate s it x).data.heap.node i = some (Boxing.blank (iterProto it.kind)) ∧
      (allocate s it x).find i = some it := by
  let o := Boxing.blank (iterProto it.kind)
  refine ⟨_,Heap.allocate_fresh s.data.heap o,Heap.node_allocate s.data.heap o,?_⟩
  exact stored _ _ _

theorem payload_iff : payload a iter e = some (w,b) ↔ Payload a iter e w b := by
  unfold payload Payload
  cases iter.view with
  | keys | values =>
    constructor
    · intro eq;cases eq;exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩;rfl
  | entries => exact Iff.rfl

theorem pack_iff : pack a iter scan = some (w,b) ↔ Packed a iter w b scan := by
  cases scan with
  | done => exact ⟨fun ok => Option.some.inj ok,fun ok => congrArg some ok⟩
  | yield _ _ =>
    constructor
    · intro ok
      obtain ⟨⟨_,_⟩,data,done⟩ := unpack ok
      exact ⟨_,_,payload_iff.mp data,Option.some.inj done⟩
    · rintro ⟨_,_,data,made⟩
      exact repack (payload_iff.mpr data) (congrArg some made)
end JsProof.Test262.KeyedIterator
