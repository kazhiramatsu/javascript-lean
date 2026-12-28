import Test262AsyncIteratorRejectRead
import ObjectStringConversion

/-!
Array.fromAsync validates the mapper before obtaining methods. The
shared Array.from branch implements this validation and GetMethod.
Lookup is on an actual descriptor heap and a throwing accessor
receives the original object with an empty argument list.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorReject
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take text word datum Reader)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)
open IteratorCells (State Memory)
open IteratorCells.Id (root source iterProto arrayProto stringProto arrayIter stringIter)
open IteratorCells (plain)
open IteratorCells.Id (root source iterProto arrayProto stringProto arrayIter stringIter)
open IteratorCells (plain)
open Assertion (Constructor Placement Case)
open KeyedTable.Read (Atom)

def Leaf.value : Leaf → V
  | .ordinary => .object IteratorCells.Id.control
  | .symbol => .symbol 204
  | .scalar d => .primitive d

def Site.label : Site → Bool
  | .asyncIterator => true
  | _ => false

inductive Origin where
  | mapper
  | nullish
  | read (k : Key)
  | noncallable (k : Key)
  | conversion
  | overflow
  | generator (asyncBody : Bool)

def Origin.error : Origin → Constructor
  | .noncallable _ | .mapper | .nullish | .conversion => .typeError
  | .overflow => .rangeError
  | .read _ | .generator _ => .testError

def realm (o : Object) : Memory := IteratorCells.realm o plain plain plain plain {}

def calls : Calls State := fun fn receiver args h =>
  if fn = IteratorCells.Id.throwFn ∧ receiver = .object source ∧ args = [] then
    IteratorCells.thrown h
  else IteratorCells.bad h

def getter := Descriptor.accessor (some IteratorCells.Id.throwFn) none true true

def lookup (h : Memory) (k : Key) :=
  Objects.get calls h source k (.object source) h.nodes.length

theorem invokes {h k out} (ok : lookup h k = some out) :
    Get calls h source k (.object source) h.nodes.length out := get_iff.mpr ok

theorem accessor (h : Memory) :
    let out := calls IteratorCells.Id.throwFn (.object source) [] h
    out.1 = .throwValue (.object h.nodes.length) ∧
      h.node h.nodes.length = none ∧ out.2.extra.error = some h.nodes.length :=
  ⟨rfl,h.allocate_fresh plain,rfl⟩

def throwing (h : Memory) (k : Key) (e : V) : Option Origin := do
  let .object id := e | none
  guard (h.extra.error = some id)
  return .read k

inductive Test where
  | absent | found (fn : Nat) | failed (reason : Origin)

def method (h : Memory) (site : Site) : Option Test := do
  let k := site.property
  let (result,t) ← lookup h k
  match result with
  | .throwValue e => return .failed (← throwing t k e)
  | .typeError => none
  | .normal v =>
    match ArrayFrom.check (IteratorCells.ops calls false) t source v with
    | .length _ => return .absent
    | .construct _ (.inr (.object fn)) => return .found fn
    | .stop .getMethod .typeError => return .failed (.noncallable k)
    | _ => none

def context (input mapper : V) : ArrayFrom.Context :=
  {constructor:=.object IteratorCells.Id.arrayCtor,items:=input,mapper
   symbol:=Symbols.Constant.asyncIterator.id}

def validate (h : Memory) (f : V) : Option Origin := do
  let .jump (.stop .mapperCheck .typeError) :=
    ArrayFrom.action (context (.object source) f) (IteratorCells.ops calls false) h .start | none
  return .mapper

def noInput (v : V) : Option Origin := do
  let .jump (.stop .getMethod .typeError) :=
    ArrayFrom.action (context v .undef) (IteratorCells.ops calls false) (realm plain) .lookup | none
  return .nullish

theorem absent_mapper (h : Memory) : validate h .undef = none := rfl

theorem invalid_mapper {h v cause} (ok : validate h v = some cause) :
    v ≠ .undef ∧ ArrayFrom.callable (IteratorCells.ops calls false) h v = false ∧
    cause = .mapper := by
  rw [validate,ArrayFrom.action] at ok
  by_cases valid : (context (.object source) v).mapper = .undef ∨
      ArrayFrom.callable (IteratorCells.ops calls false) h (context (.object source) v).mapper = true
  · rw [ite_eq_left valid] at ok;cases ok
  · rw [ite_eq_right valid] at ok
    cases ok
    refine ⟨fun eq => valid (.inl eq),?_,rfl⟩
    cases b : ArrayFrom.callable (IteratorCells.ops calls false) h v with
    | true => exact False.elim (valid (.inr b))
    | false => rfl

def codec : Objects.Strings.Codec := ⟨fun _ => none,fun _ => none,fun _ => none⟩

def convert : V → Option (Objects.Completion Nat) := fun x =>
  (codec.asNumber x).map fun out => out.map (fun n => ArraySearch.toLength (ArraySearch.truncate n))

theorem bigint_error (i : Int) : convert (.primitive (.big i)) = some .typeError := rfl

theorem natural_length {n : Nat} (small : n ≤ ArraySearch.limit) :
    convert (ArrayFrom.index n) = some (.normal n) := by
  change some (Objects.Completion.normal (ArraySearch.toLength
    (ArraySearch.truncate (Number.ofNat n)))) = _
  rw [ArraySearch.trunc_nat (Nat.le_trans small (by decide)),ArraySearch.toLength,
    Nat.min_eq_left small]
end JsProof.Test262.AsyncIteratorReject
