import Test262ArrayPrepareAttempts

/-!
ArraySpeciesCreate only needs its non-array branch for this call
form. The size cap is applied to the result, after LengthOfArrayLike
and the IsCallable check. Map uses the captured length, filter zero.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayPrepare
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
def rangeError (h : Memory) : Outcome State ObjectId :=
  let (e,t) := exception rangeProto h
  (.throwValue e,t)

def create (h : Memory) (n : Nat) : Option (Outcome State ObjectId) :=
  if n ≤ Arrays.maxLength then IteratorCells.arrayTarget h (some n)
  else some (rangeError h)

def species : ArraySpecies.Ops State :=
  { IteratorCells.species with
    isArray := fun h i => if i = source then some (.normal false,h) else none
    fresh := create }

def runBody (p : Call) (h : Memory) (value index : V) : Option Reply := do
  match p.body with
  | .constant b => return (.normal (flag b),h)
  | .mark b answer =>
    let v := (answer.map flag).getD .undef
    return (.normal v,← IteratorMutate.setValue h global (slotKey p.body) (flag b))
  | .save bound =>
    let .primitive (.number n) := value | none
    let b := n.gt (.ofNat bound)
    return (.normal .undef,← IteratorMutate.setValue h global (slotKey p.body) (flag b))
  | .compare less bound =>
    let .primitive (.number n) := value | none
    let b := if less then n.lt (.ofNat bound) else n.gt (.ofNat bound)
    return (.normal (flag b),h)
  | .fold v i =>
    let a := GeneratorMeta.strict value (num v)
    let b := if a then GeneratorMeta.strict index (num i) else false
    return (.normal (flag b),h)

def invoke (p : Call) (h : Memory) (fn : Invocation) : Option Reply := do
  guard (fn.thisArg = .undef ∧ fn.callback = .object mapFn)
  let args := if p.method.folds then fn.args.tail else fn.args
  let [v,i,.object obj] := args | none
  guard (obj = source)
  runBody p h v i

def ops (p : Call) : ArrayCallback.Ops State :=
  { IteratorCells.callback .undef with
    base:=ArraySearch.ordinary IteratorCells.invoke IteratorCells.box (convert p)
    allocate:=ArraySpecies.create species
    invoke:=invoke p }

def Call.request (p : Call) : ArrayCallback.Request :=
  ⟨p.method,.object source,.object mapFn,p.seed.map num⟩

variable {p : Call} {h t : Memory} {n : Nat}

theorem species_nonarray (p : Call) (h : Memory) (n : Nat) :
    (ops p).allocate h source n = create h n :=
  ArraySpecies.non_array (ops:=species) (id:=source) rfl n

theorem oversized (h : Memory) (tooBig : Arrays.maxLength < n) :
    ArraySpecies.Creates species h source n (rangeError h) := by
  apply ArraySpecies.create_iff.mp
  rw [ArraySpecies.non_array (t:=h) (show species.isArray h source = _ from rfl)]
  change create h _ = _
  rw [create,ite_eq_right (Nat.not_le_of_lt tooBig)]

theorem result_array {i} (ok : (ops p).allocate h source n = some (.normal i,t)) :
    n ≤ Arrays.maxLength ∧
    Arrays.Constructs (some arrayProto) (ArrayFrom.args (some n))
      (some (Arrays.build (some arrayProto) n [])) ∧
    h.node i = none ∧ t.node i = some (Arrays.build (some arrayProto) n []) := by
  rw [species_nonarray,create] at ok
  split at ok
  · obtain ⟨made,absent,found,_⟩ := IteratorCells.array_created ok
    exact ⟨by assumption,made,absent,found⟩
  · cases ok

theorem probe_body {log : Trail State} {ev fn}
    (ok : ArrayCallback.Executes (ops p) h p.request log)
    (mem : ev ∈ log.events) (called : ev.call = some fn) :
    ∃ prior result, invoke p prior fn = some result := by
  cases ok with
  | typeError | thrown => cases mem
  | ready prep visits =>
    obtain ⟨prior,result,ran⟩ := visits.called mem called
    rw [(BranchScripts.same_request prep).1] at ran
    exact ⟨_,_,ran⟩
end JsProof.Test262.ArrayPrepare
