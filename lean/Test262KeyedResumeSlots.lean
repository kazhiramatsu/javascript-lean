import Test262KeyedIterator
import ObjectGeneratorValidate
import ObjectKeyedAppendVisit

/-!
ECMA-262 (2025) §§24.1.5.2 and 24.2.6.2. The two next functions
share Function.prototype.call. A private slot is attached only to each
freshly allocated iterator. The method is selected before its argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedResume
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedIterator (Iterator State View iterProto nextId method defaultView canonicalView)
open KeyedTable (Brand verifyRead verify_iff bound bound_iff)
open ObjectBox (World)
open Keyed (Cursor Scan)
open Generator (Phase Located Valid)

def tagKey := Key.symbol Symbols.Constant.toStringTag.id

def tag (b : Brand) := str (b.label ++ " Iterator")

def extend (h : World) (b : Brand) : World :=
  let h := h.setNode (nextId b) (GeneratorMeta.fn ObjectBox.Brand.function.prototype "next" 0)
  h.setNode (iterProto b) ((KeyedIterator.iteratorPrototype b).put tagKey
    (.data (tag b) false false true))

def initial : State := {data := {heap := extend (extend KeyedIterator.realm .map) .set}}

def select (b : Brand) (form : Option View) := canonicalView b (form.getD (defaultView b))

def property : Option View → Key
  | none => .symbol Symbols.Constant.iterator.id
  | some v => key v.label

def allocate (s : State) (it : Iterator) : ObjectId × State :=
  let (i,h) := s.data.heap.allocate (Boxing.blank (iterProto it.kind))
  (i,State.store {s with data := {s.data with heap := h}} i it)

def spawn (s : State) (id : ObjectId) (form : Option View) : Option (ObjectId × State) := do
  let t ← s.data.table id
  guard (decide (t.kind.weak = false))
  let view := select t.kind form
  verifyRead s.data.heap id (property form) (.object (method t.kind view))
  return allocate s ⟨id,t.kind,view,.openAt 0⟩

def Spawned (s : State) (id : ObjectId) (form : Option View) (i : ObjectId) (u : State) :=
  ∃ b xs, s.data.table id = some ⟨b,xs⟩ ∧ b.weak = false ∧
    ClassBoxed.Data s.data.heap id (property form) (.object (method b (select b form))) ∧
    allocate s ⟨id,b,select b form,.openAt 0⟩ = (i,u)

def phase : Cursor → Phase
  | .closed => .completed
  | .openAt 0 => .suspendedStart
  | .openAt (_+1) => .suspendedYield

def slot (s : State) (i : ObjectId) : Generator.Slots Brand Iterator :=
  match s.find i with
  | none => .noState
  | some it => .present it.kind (phase it.cursor) it

variable {s t : State} {i id : ObjectId} {form : Option View}
  {b : Brand} {v : V} {it : Iterator} {g : Located Iterator}

theorem spawn_iff : spawn s id form = some (i,t) ↔ Spawned s id form i t := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,src,rest⟩ := unpack ok
    obtain ⟨_,strong,rest⟩ := unpack rest
    obtain ⟨_,look,done⟩ := unpack rest
    exact ⟨_,_,src,of_decide_eq_true (guarded strong),verify_iff.mp look,Option.some.inj done⟩
  · rintro ⟨_,_,src,strong,look,made⟩
    exact repack src (repack (x:=()) (by dsimp only;rw [decide_eq_true strong];rfl)
      (repack (verify_iff.mpr look) (congrArg some made)))

theorem fresh (made : allocate s it = (i,t)) :
    s.data.heap.node i = none ∧ t.data.heap.node i = some (Boxing.blank (iterProto it.kind)) ∧
    t.find i = some it ∧ t.data.tables = s.data.tables := by
  cases made
  exact ⟨Heap.allocate_fresh s.data.heap (Boxing.blank (iterProto it.kind)),
    Heap.node_allocate s.data.heap (Boxing.blank (iterProto it.kind)),KeyedIterator.stored _ _ _,rfl⟩

theorem phase_ready (c : Cursor) : phase c ≠ .executing := by
  cases c with
  | closed => intro eq;cases eq
  | openAt k => cases k <;> intro eq <;> cases eq

theorem valid_iff : Valid (slot s) b v g ↔
    v = .object g.address ∧ s.find g.address = some g.context ∧
    g.context.kind = b ∧ g.phase = phase g.context.cursor := by
  constructor
  · rintro ⟨receiver,found,_⟩
    rw [slot] at found
    cases eq : s.find g.address with
    | none => rw [eq] at found;cases found
    | some actual =>
      rw [eq] at found
      obtain ⟨same,p,ctx⟩ := Generator.Slots.present.inj found
      exact ⟨receiver,congrArg some ctx,ctx ▸ same,ctx ▸ p.symm⟩
  · rintro ⟨receiver,found,kind,state⟩
    refine ⟨receiver,?_,by rw [state];exact phase_ready _⟩
    rw [slot,found,state,← kind]

theorem ready (found : s.find i = some it) :
    Valid (slot s) it.kind (.object i) ⟨i,phase it.cursor,it⟩ :=
  valid_iff.mpr ⟨rfl,found,rfl,rfl⟩

end JsProof.Test262.KeyedResume
