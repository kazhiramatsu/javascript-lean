import Test262IteratorInnerRepeat

/-!
A precise depth boundary. The generator yields the captured array
once. Its members have real callable methods that throw Test262Error,
so attempting another flatten would not silently agree. Array.from
returns the same member identities in order. A separate mapper
captures one new generator for each forwarding arrow.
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

def methodEffects : Actions :=
  ⟨fun h id => match (data h).methods.lookup id with
     | some (.action _) => true
     | _ => false,
   fun id self args h => do
     let .object _ := self | none
     guard args.isEmpty
     let .action a ← (data h).methods.lookup id | none
     return IteratorTrace.action h a⟩

def poisoned : Memory → List KeyName → List V × Memory
  | h,[] => ([],h)
  | h,k::ks =>
    let (methodId,t) := IteratorTrace.insert h (.action ⟨none,.raise "Test262Error"⟩)
    let (i,u) := t.allocate {prototype := some root,properties := [(k.key,.fresh (.object methodId))]}
    let (rest,z) := poisoned u ks
    (.object i::rest,z)

theorem counts (h : Memory) (members : List KeyName) :
    (poisoned h members).1.length = members.length := by
  induction members generalizing h with
  | nil => rfl
  | cons k ks ih => rw [poisoned,List.length_cons,List.length_cons,ih]

def yielded (gen arr : ObjectId) : Actions :=
  ⟨fun _ id => id == IteratorStream.advanceFn,
   fun _ self args h => do
     guard (decide (self = .object gen) && args.isEmpty)
     match (data h).sequences.lookup gen with
     | some [] => return result h .undef true
     | some [.flag true] => return result (sequence h gen []) (.object arr) false
     | _ => none⟩

theorem yields_once {h : Memory} {gen} (arr : ObjectId)
    (pending : (data h).sequences.lookup gen = some [.flag true]) :
    (yielded gen arr).run IteratorStream.advanceFn (.object gen) [] h =
      some (result (sequence h gen []) (.object arr) false) ∧
    (data (result (sequence h gen []) (.object arr) false).2).sequences.lookup gen = some [] := by
  constructor
  · change (do guard (decide ((Objects.Value.object gen) = Objects.Value.object gen) && ([] : List V).isEmpty)
               match (data h).sequences.lookup gen with
               | some [] => return result h .undef true
               | some [.flag true] => return result (sequence h gen []) (.object arr) false
               | _ => none) = _
    rw [pending,decide_eq_true rfl]
    rfl
  · change ((gen,[])::(data h).sequences).lookup gen = some []
    have eq : (gen == gen) = true := Nat.beq_refl _
    rw [List.lookup_cons,eq]

def identity (h : Memory) (v : V) (_ : Number) : Option Response := some (.normal v,h)

def level (members : List KeyName) : Option Memory := do
  let (xs,h) := poisoned IteratorFrom.initial members
  let o ← Arrays.literal (some IteratorTrace.arrayProto) (xs.map some)
  let (arr,h) := h.allocate o
  let (.object gen,h) := IteratorStream.create h IteratorStream.finiteProto [.flag true] | none
  let methods := extend (yielded gen arr) (extend ValuesPath.actions methodEffects)
  let (a,i,t) ← start methods identity h gen
  let z ← IteratorBox.Driver.compare a t i (.object i) xs
  guard (decide (IteratorStream.readArray z arr = some xs))
  return z

theorem preserved {members z} (ok : level members = some z) :
    ∃ a t i, IteratorBox.Driver.compare a t i (.object i)
      (poisoned IteratorFrom.initial members).1 = some z := by
  unfold level at ok
  obtain ⟨o,_,rest⟩ := unpack ok
  obtain ⟨⟨a,i,t⟩,_,rest⟩ := unpack rest
  obtain ⟨u,done,rest⟩ := unpack rest
  obtain ⟨_,_,eq⟩ := unpack rest
  cases eq
  exact ⟨a,t,i,done⟩

def delegated : Actions :=
  ⟨fun h id => (localValue h (privateKey id)).isSome,
   fun id _ args h => do
     guard args.isEmpty
     let .object inner ← localValue h (privateKey id) | none
     IteratorStream.access IteratorShape.ordinary h inner nextKey⟩

def capture (g : Source) (v : Datum) : Mapper := fun h _ _ => do
  let (ctx,obj,t) ← IteratorFrom.forward h g (some v)
  let [(id,.forward inner)] := ctx.users | none
  let u ← remember t id (.object inner)
  return (.normal obj,u)

theorem fresh_delegate {g v h x n out} (ok : capture g v h x n = some out) :
    ∃ ctx obj t id inner, IteratorFrom.forward h g (some v) = some (ctx,obj,t) ∧
      ctx.users = [(id,.forward inner)] ∧ out.1 = .normal obj ∧
      localValue t (privateKey id) = none ∧
      localValue out.2 (privateKey id) = some (.object inner) := by
  obtain ⟨⟨ctx,obj,t⟩,created,rest⟩ := unpack ok
  dsimp only at rest
  cases users : ctx.users with
  | nil => rw [users] at rest;cases rest
  | cons pair tail =>
    cases pair with
    | mk id code =>
      cases tail with
      | cons => rw [users] at rest;cases code <;> cases rest
      | nil =>
        cases code with
        | forward inner =>
          rw [users] at rest
          obtain ⟨u,made,eq⟩ := unpack rest
          cases eq
          exact ⟨_,_,_,_,_,created,users,rfl,remembered made⟩
        | _ => rw [users] at rest;cases rest

def oneFallback (g source : Source) (h : Memory) (item : IteratorFrom.Fallback) : Option Memory := do
  let (a,i,t) ← generated delegated (capture source item.symbol) h g
  match item.expected with
  | none =>
    let (.typeError,z) ← IteratorBox.Driver.ask a t i .next | none
    return z
  | some xs => IteratorBox.Driver.compare a t i (.object i) (xs.map Value.primitive)

theorem fallback_abrupt {g source h z} {item : IteratorFrom.Fallback} (expected : item.expected = none)
    (ok : oneFallback g source h item = some z) :
    ∃ a i t, generated delegated (capture source item.symbol) h g = some (a,i,t) ∧
      IteratorTrace.Dispatched (IteratorBox.Driver.core a) t i .next (.typeError,z) := by
  rw [oneFallback,expected] at ok
  obtain ⟨⟨a,i,t⟩,got,rest⟩ := unpack ok
  obtain ⟨⟨exit,u⟩,asked,eq⟩ := unpack rest
  cases exit with
  | typeError =>
    cases eq
    exact ⟨_,_,_,got,(IteratorBox.Driver.asked asked).2.1⟩
  | _ => cases eq
end JsProof.Test262.IteratorInner
