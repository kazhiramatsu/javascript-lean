import Test262ArrayZeroRealm

/-!
A callback returning new Array(n) performs a real allocation. The
map and filter destinations use the shared ArraySpeciesCreate and
array-element writes. Child instances are not arrays.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayZero
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayCallback.Gap (Replayed)
open ArrayPrepare (installed available functionProto callId)
open ArrayInherited (spawn child ctor lookup)
def allocate (h : Memory) (n : Nat) : Option Reply := do
  let (.normal i,t) ← IteratorCells.arrayTarget h (some n) | none
  return (.normal (.object i),t)

theorem allocation {h n r} (ok : allocate h n = some r) :
    ∃ i, r.1 = .normal (.object i) ∧ h.node i = none ∧
      r.2.node i = some (Arrays.build (some arrayProto) n []) ∧
      Arrays.Constructs (some arrayProto) (ArrayFrom.args (some n))
        (some (Arrays.build (some arrayProto) n [])) ∧
      GeneratorMeta.truth (.object i) = true := by
  obtain ⟨⟨result,_⟩,created,rest⟩ := unpack ok
  cases result with
  | normal i =>
    cases rest
    obtain ⟨made,fresh,hit,_⟩ := IteratorCells.array_created created
    exact ⟨i,rfl,fresh,hit,made,rfl⟩
  | _ => cases rest

def setFlag (h : Memory) : Option Bool → Option Memory
  | none => some h
  | some b => setValue h global accessedKey (flag b)

def invoke (b : Body) (h : Memory) (fn : Invocation) : Option Reply := do
  guard (fn.callback = .object mapFn)
  match b with
  | .empty => return (.normal .undef,h)
  | .mark mark => return (.normal .undef,← setFlag h (some mark))
  | .compare mark n =>
    let t ← setFlag h mark
    let .primitive (.number v)::_ := fn.args | none
    return (.normal (flag (v.gt (.ofNat n))),t)
  | .allocate n => allocate h n

def species (p : Program) (id : ObjectId) : ArraySpecies.Ops State :=
  { IteratorCells.species with
    isArray := fun h i => if i = id then some (.normal p.receiver.direct,h) else none }

def ops (p : Program) (id : ObjectId) : ArrayCallback.Ops State :=
  { IteratorCells.callback .undef with
    base:=ArraySearch.ordinary IteratorCells.invoke IteratorCells.box (convert p.receiver.width)
    invoke:=invoke p.body,allocate:=ArraySpecies.create (species p id) }

def request (p : Program) (id : ObjectId) : ArrayCallback.Request :=
  ⟨p.method,.object id,.object mapFn,none⟩

def Program.bound (p : Program) : Nat := if p.receiver.direct then 1 else 0

def evaluate (p : Program) (i : ObjectId) (h : Memory) :=
  ArrayCallback.run (ops p i) h (request p i) p.bound

variable {p : Program} {i n : Nat} {h t : Memory} {r : Trail State}

theorem execute_iff : evaluate p i h = some r ↔
    ArrayCallback.Executes (ops p i) h (request p i) r ∧ r.events.length ≤ p.bound :=
  ArrayCallback.run_iff

theorem species_created {out} (ok : (ops p i).allocate h i n = some out) :
    ArraySpecies.Creates (species p i) h i n out := ArraySpecies.create_iff.mp ok

theorem child_fresh {j} (over : p.receiver.direct = false)
    (ok : (ops p i).allocate h i n = some (.normal j,t)) :
    h.node j = none ∧ t.node j = some (Arrays.build (some arrayProto) n []) ∧
    t.extra.destinations = j::h.extra.destinations := by
  have no : (species p i).isArray h i = some (.normal false,h) := by
    change (if i = i then some (Objects.Completion.normal p.receiver.direct,h) else none) = _
    rw [ite_eq_left rfl,over]
  change ArraySpecies.create _ _ _ _ = _ at ok
  rw [ArraySpecies.non_array no] at ok
  exact (IteratorCells.array_created ok).2

theorem zero_view (over : p.receiver.direct = false) (ok : evaluate p i h = some r) :
    r.events = [] := by
  have bound := (execute_iff.mp ok).2
  rw [Program.bound,over] at bound
  exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero bound)
end JsProof.Test262.ArrayZero
