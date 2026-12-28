import Test262IteratorInnerRead

/-!
Two operational forms of a repeated value. In the array case,
Array.prototype.push is evaluated once per trip, with a separate
length update. In the iterator case, next inspects and updates the
counter stored under that fresh function's identity on each demand.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorInner
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum number)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root setLocal localValue stuck)
open Iteration (Record)
open Iteration.Helper (Request)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open IteratorStream (completed complete_ok Source iteratorKey)
open IteratorFrom (func cfg)
open IteratorBox.Driver (Actions)
open IteratorTrace (save sequence result)

def fill (array : ObjectId) (v : Number) : Nat → Number → Memory → Option Memory
  | 0,_,_ => none
  | n+1,i,h => do
    if i.lt v then
      let t ← Iteration.Append.push h array [.primitive (.number v)]
      let j ← IteratorStream.progress true i
      fill array v n j t
    else return h

inductive Filled (array : ObjectId) (v : Number) : Number → Memory → Memory → Prop where
  | stop : i.lt v = false → Filled array v i h h
  | step : i.lt v = true → Iteration.Append.push h array [.primitive (.number v)] = some t →
      IteratorStream.progress true i = some j → Filled array v j t z → Filled array v i h z

theorem filled {array v n i h z} (ok : fill array v n i h = some z) :
    Filled array v i h z := by
  induction n generalizing i h with
  | zero => cases ok
  | succ n ih =>
    rw [fill] at ok
    cases lt : i.lt v with
    | false =>
      rw [lt] at ok
      cases ok
      exact .stop lt
    | true =>
      rw [lt] at ok
      obtain ⟨t,write,rest⟩ := unpack ok
      obtain ⟨j,inc,rest⟩ := unpack rest
      exact .step lt write inc (ih rest)

def repeated (h : Memory) (array : Bool) (i v : Number) : Option Response := do
  if array then
    let (id,t) := h.allocate IteratorStream.fresh
    let z ← fill id v 24 i t
    return (.normal (.object id),z)
  let (fn,t) := IteratorTrace.insert h .advance
  let u := sequence t fn [.number i,.number v]
  return IteratorTrace.allocate u {prototype := some root,properties := [(nextKey,.fresh (.object fn))]}

theorem pushed {h i v out} (ok : repeated h true i v = some out) :
    ∃ a t, h.allocate IteratorStream.fresh = (a,t) ∧ Filled a v i t out.2 ∧
      out.1 = .normal (.object a) := by
  rw [repeated] at ok
  obtain ⟨z,loop,eq⟩ := unpack ok
  cases eq
  exact ⟨_,_,rfl,filled loop,rfl⟩

theorem captured {h i v out} (ok : repeated h false i v = some out) :
    ∃ fn t, IteratorTrace.insert h .advance = (fn,t) ∧ h.node fn = none ∧
      out = IteratorTrace.allocate (sequence t fn [.number i,.number v])
        {prototype := some root,properties := [(nextKey,.fresh (.object fn))]} ∧
      (data out.2).sequences.lookup fn = some [.number i,.number v] := by
  cases ok
  refine ⟨_,_,rfl,h.allocate_fresh {},rfl,?_⟩
  change ((h.nodes.length,[.number i,.number v])::(data h).sequences).lookup h.nodes.length = _
  have same : (h.nodes.length == h.nodes.length) = true := Nat.beq_refl _
  rw [List.lookup_cons,same]

def advance (h : Memory) (fn : ObjectId) : Option Response := do
  let [.number i,.number v] ← (data h).sequences.lookup fn | none
  if i.lt v then
    let j ← IteratorStream.progress true i
    return result (sequence h fn [.number j,.number v]) (.primitive (.number v)) false
  return result h .undef true

theorem advanced {h : Memory} {fn i v out}
    (ready : (data h).sequences.lookup fn = some [.number i,.number v])
    (run : advance h fn = some out) :
    (i.lt v = false ∧ out = result h .undef true) ∨
    (i.lt v = true ∧ ∃ j, IteratorStream.progress true i = some j ∧
      out = result (sequence h fn [.number j,.number v]) (.primitive (.number v)) false ∧
      (data out.2).sequences.lookup fn = some [.number j,.number v]) := by
  rw [advance,ready] at run
  change (if i.lt v then do
    let j ← IteratorStream.progress true i
    return result (sequence h fn [.number j,.number v]) (.primitive (.number v)) false
    else some (result h .undef true)) = some out at run
  cases lt : i.lt v with
  | false =>
    rw [lt] at run
    cases run
    exact .inl ⟨rfl,rfl⟩
  | true =>
    rw [lt] at run
    obtain ⟨j,inc,eq⟩ := unpack run
    cases eq
    refine .inr ⟨rfl,j,inc,rfl,?_⟩
    change ((fn,[.number j,.number v])::(data h).sequences).lookup fn = _
    have same : (fn == fn) = true := Nat.beq_refl _
    rw [List.lookup_cons,same]

def repeatMethods : Actions :=
  ⟨fun h id => match (data h).methods.lookup id with
     | some .advance => true
     | _ => false,
   fun id self args h => do
     let .object i := self | none
     guard (args.isEmpty && decide (staticRead h i nextKey = some (.object id)))
     advance h id⟩

abbrev Mapper := Memory → V → Number → Option Response

def mapActions (id : ObjectId) (f : Mapper) : Actions :=
  ⟨fun _ i => id == i,
   fun _ self args h => do
     let .primitive .undef := self | none
     let [x,.primitive (.number n)] := args | none
     f h x n⟩

theorem applied (id : ObjectId) (f : Mapper) (h : Memory) (v : V) (n : Number) :
    (mapActions id f).run id .undef [v,.primitive (.number n)] h = f h v n := rfl

def start (a : Actions) (f : Mapper) (h : Memory) (outer : ObjectId) :
    Option (Actions × ObjectId × Memory) := do
  let (id,t) := h.allocate func
  let methods := extend (mapActions id f) a
  let (i,z) ← IteratorBox.Driver.start methods t outer id
  return (methods,i,z)

theorem started {a f h outer methods i z} (ok : start a f h outer = some (methods,i,z)) :
    ∃ id t, h.allocate func = (id,t) ∧ methods = extend (mapActions id f) a ∧
      IteratorBox.Driver.start methods t outer id = some (i,z) := by
  obtain ⟨⟨id,t⟩,got,eq⟩ := unpack ok
  cases eq
  exact ⟨_,_,rfl,rfl,got⟩

def generated (a : Actions) (f : Mapper) (h : Memory) (g : Source) :
    Option (Actions × ObjectId × Memory) := do
  let (.object i,t) ← IteratorStream.instantiate h g | none
  start a f t i

def repeatRun (g : Source) (array : Bool) (i : Number) (xs : List Datum) : Option Memory := do
  let f : Mapper := fun h v _ => do
    let .primitive (.number n) := v | none
    repeated h array i n
  let (a,j,t) ← generated repeatMethods f IteratorFrom.initial g
  IteratorBox.Driver.compare a t j (.object j) (xs.map Value.primitive)
end JsProof.Test262.IteratorInner
