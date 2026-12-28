import Test262IteratorArgumentsRead

/-!
The arguments object can be observed only through its length. An
accepted assertion at zero entails that the actual argument list was
empty. Counter changes take effect after the assertion and before the
new result is constructed.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorArguments
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method Binding staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Request)
open IteratorTrace (Cell Memory Response data save stuck root arrayProto helperProto)
open Iteration (Record)
open IteratorTrace (localValue setLocal bump dispatch)
open IteratorStream (Env)

open ArrayCallback (argumentRecord argument_length indexValue)

def arity (args : List V) (n : Nat) : Bool :=
  decide ((argumentRecord root args).own Assign.lengthKey =
    some (.data (indexValue n) true false true))

theorem arity_iff {args n} :
    arity args n = true ↔ Number.ofNat args.length = Number.ofNat n := by
  rw [arity,argument_length,decide_eq_true_eq]
  constructor
  · intro same
    exact Datum.number.inj (Value.primitive.inj (Descriptor.data.inj (Option.some.inj same)).1)
  · intro same
    unfold indexValue
    rw [same]

theorem no_arguments {args} : arity args 0 = true ↔ args = [] := by
  rw [arity_iff]
  constructor
  · intro same
    have empty := (Number.natural_zero_iff args.length).mp (by rw [same];rfl)
    cases args with
    | nil => rfl
    | cons => cases empty
  · rintro rfl;rfl

def perform (h : Memory) (args : List V) : Action → Option Response
  | .constant v => some (IteratorTrace.result h (.primitive v) false)
  | .count n x => do
    guard (arity args n)
    let t ← bump h (some x)
    let v ← localValue t x
    return IteratorTrace.result t v false
  | .close n x => do
    guard (arity args n)
    let t ← bump h (some x)
    return IteratorTrace.allocate t {prototype := some root}

theorem next_checked {h args x out} (ok : perform h args (.count 0 x) = some out) :
    args = [] ∧ ∃ t v, bump h (some x) = some t ∧ localValue t x = some v ∧
      out = IteratorTrace.result t v false := by
  obtain ⟨_,len,rest⟩ := unpack ok
  obtain ⟨t,inc,rest⟩ := unpack rest
  obtain ⟨v,got,eq⟩ := unpack rest
  cases eq
  exact ⟨no_arguments.mp (guarded len),t,v,inc,got,rfl⟩

theorem close_checked {h args x out} (ok : perform h args (.close 0 x) = some out) :
    args = [] ∧ ∃ t, bump h (some x) = some t ∧
      out = IteratorTrace.allocate t {prototype := some root} := by
  obtain ⟨_,len,rest⟩ := unpack ok
  obtain ⟨t,inc,eq⟩ := unpack rest
  cases eq
  exact ⟨no_arguments.mp (guarded len),t,inc,rfl⟩

inductive Code where
  | member (owner : ObjectId) (body : Action)
  | iterator (owner : ObjectId)
  | callback (f : Callback)

structure State where
  heap : Memory := IteratorTrace.initial
  methods : List (ObjectId × Code) := []

def saveHeap (s : State) (h : Memory) : State := {s with heap := h}

def install (s : State) (f : Code) : ObjectId × State :=
  let (i,h) := s.heap.allocate {}
  (i,⟨h,(i,f)::s.methods⟩)

def declare (s : State) (x : String) (v : V) : Option State := do
  guard ((localValue s.heap x).isNone)
  return saveHeap s (setLocal s.heap x true v)

def addIterator (s : State) (i : ObjectId) (o : Object) (on : Bool) : Object × State :=
  if on then
    let (id,t) := install s (.iterator i)
    (o.put (.symbol Symbols.Constant.iterator.id) (.fresh (.object id)),t)
  else (o,s)

def literal (s : State) (spec : Literal) : Option State := do
  let (i,h) := s.heap.allocate {}
  let (o,t) := addIterator (saveHeap s h) i {prototype := some root} spec.iterable
  let (fn,t) := install t (.member i spec.next)
  let o := o.put nextKey (.fresh (.object fn))
  let (o,t) := match spec.close with
    | none => (o,t)
    | some action =>
      let (f,t) := install t (.member i action)
      (o.put returnKey (.fresh (.object f)),t)
  declare (saveHeap t (t.heap.setNode i o)) spec.name (.object i)

def function (s : State) (x : String) (fn : Callback) : Option State := do
  let (id,t) := install s (.callback fn)
  declare t x (.object id)
end JsProof.Test262.IteratorArguments
