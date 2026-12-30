import ObjectArguments
import Test262HarnessSelf

/-!
Indexed data observations for the pinned assert.compareArray. The
projected prototype has no length or indexed properties. Array holes
survive allocation, array-like objects use ordinary writable data and
a function without parameters has no argument aliases in either mode.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessArray
open Objects Values
open Objects.Assign (indexKey lengthKey)
open GeneratorMeta (ascii key num str flag V unpack repack guarded)
open TryCatch (World)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

/-- A known absent slot differs from an unsupported lookup. All
observable properties are data in the projected realm. -/
def slot (h : World) (i : ObjectId) (k : Key) : Option (Option V) := do
  match ← search h i k h.nodes.length with
  | none => some none
  | some ⟨_,.data v ..⟩ => some (some v)
  | some _ => none

def read (h : World) (i : ObjectId) (k : Key) : Option V := do
  let value ← slot h i k
  return value.getD .undef

theorem slot_read {h i k v} (ok : slot h i k = some v) :
    get TryCatch.calls h i k (.object i) h.nodes.length = some (.normal (v.getD .undef),h) := by
  unfold slot at ok
  obtain ⟨r,hit,result⟩ := unpack ok
  rw [Objects.get,hit]
  cases r with
  | none => cases result; rfl
  | some found =>
    obtain ⟨j,desc⟩ := found
    cases desc <;> cases result
    rfl

theorem read_get {h i k v} (ok : read h i k = some v) :
    get TryCatch.calls h i k (.object i) h.nodes.length = some (.normal v,h) := by
  unfold read at ok
  obtain ⟨r,hit,result⟩ := unpack ok
  cases result
  exact slot_read hit

structure Receiver where
  id : ObjectId
  count : Nat
  deriving DecidableEq

def sized (h : World) (r : Receiver) : Option Unit := do
  guard (decide (r.count ≤ Arrays.maxLength))
  let n ← read h r.id lengthKey
  guard (decide (n = num r.count))

def Sized (h : World) (r : Receiver) :=
  r.count ≤ Arrays.maxLength ∧
  get TryCatch.calls h r.id lengthKey (.object r.id) h.nodes.length =
    some (.normal (num r.count),h)

theorem length_ok {h r} (ok : sized h r = some ()) : Sized h r := by
  unfold sized at ok
  obtain ⟨_,small,rest⟩ := unpack ok
  obtain ⟨v,hit,eq⟩ := unpack rest
  have size := of_decide_eq_true (guarded eq)
  subst v
  exact ⟨of_decide_eq_true (guarded small),read_get hit⟩

def allocate (s : World) (o : Object) (n : Nat) : Receiver × World :=
  let (i,h) := s.allocate o
  (⟨i,n⟩,h)

def literal (s : World) (xs : Arrays.Slots) : Option (Receiver × World) := do
  let obj ← Arrays.literal (some 0) xs
  return allocate s obj xs.length

def arguments (s : World) (xs : List V) : Receiver × World :=
  allocate s (Arguments.visible 0 xs) xs.length

def arrayLike (s : World) (xs : List V) : Receiver × World :=
  allocate s {prototype := some 0, properties :=
    (lengthKey,.fresh (num xs.length)) :: Arrays.cells 0 (xs.map some)} xs.length

theorem actual_index (xs : List V) (i : Nat) (small : xs.length ≤ Arrays.maxLength)
    (bounded : i < Arrays.maxLength) :
    (Arguments.visible 0 xs).own (indexKey i) =
      (Arguments.atIndex xs i).map Descriptor.fresh :=
  Arguments.initial_index _ _ _ small bounded

theorem holes_read_like_undefined :
    let o := HarnessSelf.initial
    let a := allocate o (Arrays.build (some 0) 1 [none]) 1
    let b := allocate o (Arrays.build (some 0) 1 [some .undef]) 1
    slot a.2 a.1.id (indexKey 0) = some none ∧
    slot b.2 b.1.id (indexKey 0) = some (some .undef) ∧
    read a.2 a.1.id (indexKey 0) = read b.2 b.1.id (indexKey 0) :=
  ⟨rfl,rfl,rfl⟩

end JsProof.Test262.HarnessArray
