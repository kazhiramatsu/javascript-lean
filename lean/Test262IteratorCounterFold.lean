import Test262IteratorCounterFilter

/-!
Each function, object, array and Symbol() expression has a fresh
identity. The reducer receives the previous result or the explicit
seed even when that value is undefined. A successful invocation
establishes the source's independent SameValue assertion before it
increments assertionCount and returns the current value.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorCounter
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
open IteratorInner (extend mapActions)
open IteratorTrace (bump)

open IteratorInner.ValuesPath (actions)
open IteratorBox.Driver (core driver)
open IteratorInner.ValuesPath (atNat)

def symbolAt (n : Nat) := n+13

theorem distinct_symbol (s : Symbols.Constant) (n : Nat) : symbolAt n ≠ s.id := by
  have lt : s.id < 13 := by cases s <;> decide
  exact (Nat.ne_of_lt (Nat.lt_of_lt_of_le lt (Nat.le_add_left 13 n))).symm

theorem symbols_unique {m n : Nat} (eq : symbolAt m = symbolAt n) : m = n :=
  Nat.add_right_cancel eq

def atom (h : Memory) (n : Nat) : Item → V × Memory
  | .literal d => (.primitive d,h)
  | .symbol => (.symbol (symbolAt n),h)
  | .object => let (i,t) := h.allocate {prototype := some root}; (.object i,t)
  | .array => let (i,t) := h.allocate IteratorStream.fresh; (.object i,t)
  | .arrow => let (i,t) := h.allocate func; (.object i,t)

def elements : Memory → Nat → List Item → List V × Memory
  | h,_,[] => ([],h)
  | h,n,x::xs =>
    let (v,t) := atom h n x
    let (vs,z) := elements t (n+1) xs
    (v::vs,z)

theorem element_count (h : Memory) (n : Nat) (xs : List Item) :
    (elements h n xs).1.length = xs.length := by
  induction xs generalizing h n with
  | nil => rfl
  | cons _ _ ih => rw [elements,List.length_cons,List.length_cons,ih]

def before (h : Memory) (array : ObjectId) (index : Number) : Option V := do
  let prev ← Compound.ArithmeticNumber.run index (.ofNat 1) .sub
  let pos ← atNat prev
  staticRead h array (Assign.indexKey pos)

theorem accessed {h array index v} (ok : before h array index = some v) (call : Calls Cell) :
    ∃ prev pos, Compound.ArithmeticNumber.run index (.ofNat 1) .sub = some prev ∧
      atNat prev = some pos ∧ Get call h array (Assign.indexKey pos) (.object array)
        h.nodes.length (.normal v,h) := by
  obtain ⟨p,subtract,rest⟩ := unpack ok
  obtain ⟨i,indexed,hit⟩ := unpack rest
  exact ⟨_,_,subtract,indexed,IteratorPlan.static_get hit call⟩

def prior (h : Memory) (array initial : ObjectId) (count : Number) : Option V :=
  if count.isZero then some (.object initial) else before h array count

def callback (array initial : ObjectId) (h : Memory) (memo v : V) (count : Number) :
    Option Response := do
  let w ← prior h array initial count
  guard (Properties.same memo w)
  let t ← bump h (some "assertionCount")
  return (.normal v,t)

theorem callback_checked {array initial h memo v count out}
    (ok : callback array initial h memo v count = some out) :
    prior h array initial count = some memo ∧ bump h (some "assertionCount") = some out.2 ∧
      out.1 = .normal v := by
  obtain ⟨w,hit,rest⟩ := unpack ok
  obtain ⟨_,yes,rest⟩ := unpack rest
  obtain ⟨t,inc,eq⟩ := unpack rest
  cases (Properties.same_iff memo w).mp (guarded yes)
  cases eq
  exact ⟨hit,inc,rfl⟩

def calls (array initial fn : ObjectId) : Actions :=
  ⟨fun _ id => fn == id, fun _ self args h => do
    let .primitive .undef := self | none
    let [memo,v,.primitive (.number count)] := args | none
    callback array initial h memo v count⟩

theorem delivered {array initial fn h memo v count out}
    (ok : (calls array initial fn).run fn .undef [memo,v,.primitive (.number count)] h = some out) :
    callback array initial h memo v count = some out := ok

def load (xs : List Item) (n : Number) : Option (ObjectId × ObjectId × ObjectId × Memory) := do
  let (vs,h) := elements IteratorFrom.initial 0 xs
  let o ← Arrays.literal (some IteratorTrace.arrayProto) (vs.map some)
  let (array,t) := h.allocate o
  let (method,u) ← IteratorBox.Driver.method actions t array (.object array)
  let (.normal (.object it),u) := (driver actions).call method (.object array) [] u | none
  let (seed,z) := (counter u "assertionCount" n).allocate {prototype := some root}
  return (array,it,seed,z)

def fold (array it seed : ObjectId) (h : Memory) : Option (V × Memory) := do
  let (fn,t) := h.allocate func
  let a := extend (calls array seed fn) actions
  let (r,u) ← prepare a .reduce t it fn
  consume a r u (.reduce fn (some (.object seed)))

theorem folded {array it seed h v z} (ok : fold array it seed h = some (v,z)) :
    ∃ fn t a r u n, h.allocate func = (fn,t) ∧ a = extend (calls array seed fn) actions ∧
      prepare a .reduce t it fn = some (r,u) ∧ n ≤ 24 ∧ Iteration.Eager.Reaches (core a) r u
        ⟨.reduce fn (some (.object seed)),0⟩ n (.normal (.value v),z) := by
  obtain ⟨⟨r,u⟩,opened,ran⟩ := unpack ok
  obtain ⟨n,le,steps⟩ := (consumed ran).2
  exact ⟨_,_,_,_,_,_,rfl,rfl,opened,le,steps⟩

def verify (array : ObjectId) (v : V) (h : Memory) : Option Memory := do
  let .primitive (.number len) ← staticRead h array Assign.lengthKey | none
  let expected ← before h array len
  guard (Properties.same v expected)
  let count ← localValue h "assertionCount"
  let second ← staticRead h array Assign.lengthKey
  guard (Properties.same count second)
  return h

theorem verified {array v h z} (ok : verify array v h = some z) :
    h = z ∧ ∃ len, staticRead h array Assign.lengthKey = some (.primitive (.number len)) ∧
      before h array len = some v ∧ localValue h "assertionCount" = some (.primitive (.number len)) := by
  obtain ⟨w,got,rest⟩ := unpack ok
  cases w with
  | primitive d =>
    cases d with
    | number len =>
      obtain ⟨last,read,rest⟩ := unpack rest
      obtain ⟨_,yes,rest⟩ := unpack rest
      obtain ⟨count,hit,rest⟩ := unpack rest
      obtain ⟨size,second,rest⟩ := unpack rest
      obtain ⟨_,same,eq⟩ := unpack rest
      cases (Properties.same_iff v last).mp (guarded yes)
      cases (Properties.same_iff count size).mp (guarded same)
      exact ⟨Option.some.inj eq,len,got,read,hit.trans (second.symm.trans got)⟩
    | _ => cases rest
  | _ => cases rest

def reduce (xs : List Item) (n : Number) : Option Memory := do
  let (a,i,seed,h) ← load xs n
  let (v,t) ← fold a i seed h
  verify a v t
end JsProof.Test262.IteratorCounter
