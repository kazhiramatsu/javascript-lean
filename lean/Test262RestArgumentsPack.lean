import Test262ArrayRealm
import Test262TemplateValuesLex
import ObjectArgumentList

/-!
Collect a binding rest element from a finite list iterator. An Array exotic tagged in the shared realm has a fresh identity, one writable enumerable configurable data property per remaining argument, and the exact suffix length.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RestArguments
open JsProof.Objects
open GeneratorMeta (V key num unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken numberToken tight)
open ArrayScripts (Realm arrayProto arrayCtor)
open Objects.Assign (lengthKey indexKey)
open Objects.FunctionDispatch (Request)

/-- ListIteratorRecord has no user hooks. A done iterator adds no
element. A yielded undefined value is a real element. -/
inductive Drain : List V → List V → Prop where
  | done : Drain [] []
  | step : Drain xs ys → Drain (v :: xs) (v :: ys)

inductive Rest : Nat → List V → List V → Prop where
  | collect : Drain xs ys → Rest 0 xs ys
  | exhausted : Rest (n+1) [] []
  | fixed : Rest n xs ys → Rest (n+1) (v::xs) ys

theorem drain_iff : Drain xs ys ↔ ys = xs := by
  constructor
  · intro ok
    induction ok with
    | done => rfl
    | step _ ih => rw [ih]
  · intro e
    subst ys
    induction xs with
    | nil => exact .done
    | cons _ _ ih => exact .step ih

theorem rest_iff : Rest n xs ys ↔ ys = xs.drop n := by
  constructor
  · intro ok
    induction ok with
    | exhausted => rfl
    | collect d => exact drain_iff.mp d
    | fixed _ ih => exact ih
  · intro e
    subst ys
    induction n generalizing xs with
    | zero => exact .collect (drain_iff.mpr rfl)
    | succ m ih =>
      cases xs with
      | nil => exact .exhausted
      | cons _ _ => exact .fixed ih

def cell : List V → Nat → Option V
  | [], _ => none
  | v::_, 0 => some v
  | _::tail, i+1 => cell tail i

theorem offset (xs : List V) (n i : Nat) :
    cell (xs.drop n) i = cell xs (n+i) := by
  induction n generalizing xs with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons _ tail => rw [Nat.succ_add];exact ih tail

theorem dense (xs : List V) (i : Nat) :
    Arrays.slot (xs.map some) i = cell xs i := by
  induction xs generalizing i with
  | nil => rfl
  | cons _ _ ih => cases i with
    | zero => rfl
    | succ j => exact ih j

def object (xs : List V) := Arrays.build (some arrayProto) xs.length (xs.map some)
def packed (h : Realm) (xs : List V) := (ArrayScripts.allocate h (object xs)).2

def Packed (h : Realm) (xs : List V) (i : ObjectId) (t : Realm) :=
  h.node i = none ∧ t.node i = some (object xs) ∧
  ArrayScripts.isArray t i = true ∧
  (object xs).prototype = some arrayProto ∧
  Arrays.lengthOf (object xs) = some (xs.length,true) ∧
  (∀ j, j < Arrays.maxLength → (object xs).own (indexKey j) = (cell xs j).map Descriptor.fresh) ∧
  (∀ j o, h.node j = some o → t.node j = some o)

theorem allocate (h : Realm) (small : xs.length ≤ Arrays.maxLength) :
    Packed h xs h.nodes.length (packed h xs) := by
  refine ⟨h.allocate_fresh (object xs), h.node_allocate (object xs), ?_, rfl,Arrays.build_length _ _ small,?_,
    fun _ _ hit => Heap.allocate_preserves hit (object xs)⟩
  · change (h.nodes.length :: h.extra.arrays).contains h.nodes.length = true
    have eq : (h.nodes.length == h.nodes.length) = true := Nat.beq_refl _
    rw [List.contains_cons,eq];rfl
  intro j valid
  have ok : (xs.map some).length ≤ Arrays.maxLength := by rw [List.length_map];exact small
  rw [object, Arrays.build_slot _ _ ok valid, dense]

def Captured (h : Realm) (n : Nat) (xs ys : List V) (i : ObjectId) (t : Realm) :=
  Rest n xs ys ∧ Packed h ys i t ∧
  ys.length = xs.length - n ∧ ∀ j, cell ys j = cell xs (n+j)

theorem capture (h : Realm) (n : Nat) (xs : List V)
    (small : (xs.drop n).length ≤ Arrays.maxLength) :
    Captured h n xs (xs.drop n) h.nodes.length (packed h (xs.drop n)) :=
  ⟨rest_iff.mpr rfl,allocate h small,List.length_drop,offset xs n⟩

theorem distinct (h : Realm) (xs ys : List V) (first : xs.length ≤ Arrays.maxLength)
    (second : ys.length ≤ Arrays.maxLength) :
    let t := packed h xs
    let u := packed t ys
    h.nodes.length ≠ t.nodes.length ∧ u.node h.nodes.length = some (object xs) ∧
    u.node t.nodes.length = some (object ys) := by
  have a := (allocate h first).2.1
  have b := allocate (packed h xs) second
  refine ⟨?_,b.2.2.2.2.2.2 _ _ a,b.2.1⟩
  intro eq
  rw [eq,b.1] at a
  cases a

end JsProof.Test262.RestArguments
