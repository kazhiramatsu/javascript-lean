import Test262IteratorAccessRead

/-!
Each successful next getter allocates a fresh callable and attaches
the captured state to its identity. The generator closure can only
delegate to a finite sequence of pure yields. A pre-test decrement
and a decrement before the result test have different stopping rules.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorAccess
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method Binding staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Request)
open IteratorTrace (Cell Memory Response data save stuck root arrayProto helperProto)
open Iteration (Record)
open IteratorTrace (bump localValue setLocal dispatch createHelper)
open IteratorStream (completed complete_ok)

structure Receiver where
  getter : Getter
  accessor : ObjectId
  owner : ObjectId

def addCounters : Memory → List (String × Number) → Option Memory
  | h,[] => some h
  | h,(x,n)::xs => do
    guard (localValue h x).isNone
    addCounters (setLocal h x true (.primitive (.number n))) xs

def make (h : Memory) (g : Getter) : Receiver × Memory :=
  let (accessor,h) := h.allocate {}
  let slot := Descriptor.accessor (some accessor) none g.borrowed true
  let (owner,h) := if g.borrowed then
      h.allocate {prototype := some root,properties := [(nextKey,slot)]}
    else
      let (ctor,h) := h.allocate
        (IteratorPlan.ctorObject (h.nodes.length+1) (some IteratorPlan.iterCtor))
      let (proto,h) := h.allocate {prototype := some iterProto,properties :=
        [(key "constructor",hidden ctor),(nextKey,slot)]}
      h.allocate {prototype := some proto}
  (⟨g,accessor,owner⟩,setLocal h g.name true (.object owner))

def initial (g : Getter) (counts : List (String × Number)) : Option (Receiver × Memory) := do
  if g.borrowed then
    let (r,h) := make IteratorStream.initial g
    return (r,← addCounters h counts)
  else return make (← addCounters IteratorStream.initial counts) g

def capture : Getter → Option (List Datum)
  | .generated code => do
    let (xs,.false) ← IteratorStream.transient code | none
    return xs
  | .decrement n _ | .plain n => some [.number (.ofNat n)]

def before (g : Getter) : Option String :=
  if g.borrowed then none else some "nextGets"

def acquire (h : Memory) (g : Getter) : Option Response := do
  let t ← bump h (before g)
  let xs ← capture g
  let (fn,u) := IteratorTrace.insert t .advance
  return (.normal (.object fn),IteratorTrace.sequence u fn xs)

theorem acquired {h g out} (ok : acquire h g = some out) :
    ∃ t xs fn u, bump h (before g) = some t ∧ capture g = some xs ∧
      IteratorTrace.insert t .advance = (fn,u) ∧ t.node fn = none ∧
      out = (.normal (.object fn),IteratorTrace.sequence u fn xs) ∧
      (data out.2).sequences.lookup fn = some xs := by
  obtain ⟨t,changed,rest⟩ := unpack ok
  obtain ⟨xs,hit,eq⟩ := unpack rest
  cases eq
  refine ⟨t,xs,(t.allocate {}).1,_,changed,hit,rfl,t.allocate_fresh _,rfl,?_⟩
  change ((t.nodes.length,xs)::(data t).sequences).lookup t.nodes.length = some xs
  have yes : (t.nodes.length == t.nodes.length) = true := Nat.beq_refl _
  rw [List.lookup_cons,yes]

def hiddenCount (v : Number) (h : Memory) (fn : ObjectId) :=
  IteratorTrace.sequence h fn [.number v]

def decrease (h : Memory) (fn : ObjectId) (v : Number) (early : Option Bool) :
    Option Response := do
  if let some stopZero := early then
    let stop := if stopZero then v.le .posZero else v.lt .posZero
    if stop then return IteratorTrace.result h .undef true
  let n ← IteratorStream.progress false v
  let t := hiddenCount n h fn
  if early.isSome || n.ge .posZero then
    return IteratorTrace.result t (.primitive (.number n)) false
  else return IteratorTrace.result t .undef true

def advance (h : Memory) (fn : ObjectId) (g : Getter) : Option Response := do
  let .advance ← (data h).methods.lookup fn | none
  let xs ← (data h).sequences.lookup fn
  match g with
  | .generated _ =>
    let t ← bump h (some "nextCalls")
    return IteratorStream.series t fn .next xs
  | .plain _ =>
    let [.number v] := xs | none
    decrease h fn v none
  | .decrement _ z =>
    let [.number v] := xs | none
    decrease h fn v (some z)

theorem generated_step {h fn code out} (ok : advance h fn (.generated code) = some out) :
    ∃ xs t, (data h).sequences.lookup fn = some xs ∧ bump h (some "nextCalls") = some t ∧
      out = IteratorStream.series t fn .next xs ∧
      (data out.2).sequences.lookup fn = some (Iteration.Series.ask xs .next).2 := by
  obtain ⟨code,_,rest⟩ := unpack ok
  cases code with
  | advance =>
    obtain ⟨xs,cap,rest⟩ := unpack rest
    obtain ⟨t,call,eq⟩ := unpack rest
    cases eq
    exact ⟨xs,t,cap,call,rfl,(IteratorStream.requested t fn .next xs).1⟩
  | _ => cases rest

theorem post_test (h : Memory) (fn : ObjectId) (m : Number)
    (decremented : IteratorStream.progress false .posZero = some m)
    (negative : m.ge .posZero = false) :
    decrease h fn .posZero none =
      some (IteratorTrace.result (hiddenCount m h fn) .undef true) ∧
    decrease h fn .posZero (some false) =
      some (IteratorTrace.result (hiddenCount m h fn)
        (.primitive (.number m)) false) ∧
    decrease h fn .posZero (some true) = some (IteratorTrace.result h .undef true) :=
  by
    refine ⟨?_,?_,rfl⟩
    · rw [decrease]
      dsimp only
      rw [decremented]
      dsimp only [bind, Option.bind]
      rw [negative]
      rfl
      exact fun _ bad => by cases bad
    · change (do
        let n ← IteratorStream.progress false .posZero
        pure (IteratorTrace.result (hiddenCount n h fn) (.primitive (.number n)) false)) = _
      exact repack decremented rfl
end JsProof.Test262.IteratorAccess
