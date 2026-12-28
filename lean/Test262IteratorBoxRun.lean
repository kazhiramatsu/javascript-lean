import Test262IteratorBoxMethods

/-!
The same value enters Array.from through GetV and a primitive-mode
generator call, or enters Iterator.from through its primitive gate.
The flatMap assertions demand the first completion and check the
positive sequence on a separate, freshly opened outer iterator.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorBox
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

def prepare (mode : Bool) (tst : NumberTest) : Option Memory := do
  let h ← install initial
  Driver.compare (actions mode none) h numberProto (.primitive (.number tst.value))
    (tst.expected.map Value.primitive)

theorem prepared {mode tst z} (ok : prepare mode tst = some z) :
    ∃ h, Objects.Set (IteratorFrom.call {}) initial numberProto iteratorKey
      (.object numberEntries) (.object numberProto) initial.nodes.length (.normal true,h) ∧
      Driver.compare (actions mode none) h numberProto (.primitive (.number tst.value))
        (tst.expected.map Value.primitive) = some z := by
  obtain ⟨h,made,checked⟩ := unpack ok
  exact ⟨_,installed made,checked⟩

def flat (mode : Bool) (h : Memory) (g : Source) (boxed : Bool) (value : Literal) :
    Option (Driver.Actions × ObjectId × Memory) := do
  let (.object i,t) ← IteratorStream.instantiate h g | none
  let (id,u) := t.allocate func
  let a := actions mode (some ⟨id,boxed,value⟩)
  let (helper,z) ← Driver.start a u i id
  return (a,helper,z)

theorem started {mode h g boxed value a i z} (ok : flat mode h g boxed value = some (a,i,z)) :
    ∃ outer t fn u, IteratorStream.instantiate h g = some (.object outer,t) ∧
      t.allocate func = (fn,u) ∧ a = actions mode (some ⟨fn,boxed,value⟩) ∧
      Driver.start a u outer fn = some (i,z) := by
  obtain ⟨⟨v,t⟩,created,rest⟩ := unpack ok
  cases v with
  | object outer =>
    obtain ⟨⟨helper,u⟩,begun,eq⟩ := unpack rest
    cases eq
    exact ⟨_,_,_,_,created,rfl,rfl,begun⟩
  | _ => cases rest

def setup (mode : Bool) : Option NumberTest → Option Memory
  | none => some initial
  | some n => prepare mode n

def flatten (mode : Bool) (g : Source) (n : Option NumberTest) (x y : Literal) (xs : List Datum) :
    Option Memory := do
  let h ← setup mode n
  let (a,i,t) ← flat mode h g false x
  let u ← Driver.rejects a t i
  let (b,j,v) ← flat mode u g true y
  Driver.compare b v j (.object j) (xs.map Value.primitive)

def Flattened (mode : Bool) (g : Source) (n : Option NumberTest) (x y : Literal) (xs : List Datum)
    (z : Memory) : Prop :=
  ∃ h a i t u b j v, setup mode n = some h ∧
    flat mode h g false x = some (a,i,t) ∧ Driver.rejects a t i = some u ∧
    flat mode u g true y = some (b,j,v) ∧
    Driver.compare b v j (.object j) (xs.map Value.primitive) = some z

theorem flatten_iff {mode g n x y xs z} :
    flatten mode g n x y xs = some z ↔ Flattened mode g n x y xs z := by
  constructor
  · intro ok
    obtain ⟨h,ready,rest⟩ := unpack ok
    obtain ⟨⟨a,i,t⟩,first,rest⟩ := unpack rest
    obtain ⟨u,failed,rest⟩ := unpack rest
    obtain ⟨⟨b,j,v⟩,second,passed⟩ := unpack rest
    exact ⟨_,_,_,_,_,_,_,_,ready,first,failed,second,passed⟩
  · rintro ⟨_,_,_,_,_,_,_,_,ready,first,failed,second,passed⟩
    exact repack ready (repack first (repack failed (repack second passed)))

def rejectNumber (mode : Bool) (h : Memory) (n : Number) : Option Memory := do
  guard (decide (staticRead h iterCtor (key "from") = some (.object IteratorShape.fromId)))
  let (.typeError,t) ← Iteration.From.run (Driver.core (actions mode none)) cfg h
    (.primitive (.number n)) | none
  return t

theorem rejected_unchanged {mode h n t} (ok : rejectNumber mode h n = some t) :
    h = t ∧ Iteration.From.Returned (Driver.core (actions mode none)) cfg h
      (.primitive (.number n)) (.typeError,t) := by
  obtain ⟨_,_,rest⟩ := unpack ok
  obtain ⟨⟨exit,u⟩,ran,eq⟩ := unpack rest
  rw [number_fails] at ran
  cases ran
  cases eq
  exact ⟨rfl,Iteration.From.run_iff.mp (number_fails _ _ _)⟩

def collect (mode : Bool) (h : Memory) (v : V) (xs : List Datum) : Option Memory := do
  let (i,t) ← convert mode h v
  Driver.compare (actions mode none) t i (.object i) (xs.map Value.primitive)

def probeValue (h : Memory) (boxed : Bool) (test : Probe) : Option (V × Memory) :=
  if boxed then construct h (.string test.value) else some (.primitive (.text test.value),h)

def probe (mode : Bool) (h : Memory) (boxed : Bool) (test : Probe) : Option Memory := do
  let (v,t) ← probeValue h boxed test
  let (_,u) ← convert mode t v
  guard (decide (localValue u "observedType" = some (.primitive test.expected)))
  return u

theorem probed {mode h boxed test u} (ok : probe mode h boxed test = some u) :
    ∃ v t i, (if boxed then construct h (.string test.value)
      else some (.primitive (.text test.value),h)) = some (v,t) ∧
      convert mode t v = some (i,u) ∧ localValue u "observedType" = some (.primitive test.expected) := by
  obtain ⟨⟨v,t⟩,made,rest⟩ := unpack ok
  obtain ⟨⟨i,z⟩,ran,rest⟩ := unpack rest
  obtain ⟨_,hit,eq⟩ := unpack rest
  cases eq
  exact ⟨_,_,_,made,ran,of_decide_eq_true (guarded hit)⟩

def fromScript (mode : Bool) (n : NumberTest) (x : Number) (test : NumberTest) (s : Text)
    (xs : List Datum) (a b : Probe) : Option Memory := do
  let h ← prepare mode n
  let t ← rejectNumber mode h x
  let (v,u) ← construct t (.numeric test.value)
  let e ← collect mode u v test.expected
  let f ← collect mode e (.primitive (.text s)) xs
  let k ← installGetter f
  let l ← probe mode k false a
  probe mode l true b

def FromScript (mode : Bool) (n : NumberTest) (x : Number) (test : NumberTest) (s : Text)
    (xs : List Datum) (a b : Probe) (z : Memory) : Prop :=
  ∃ h v u e f k l, prepare mode n = some h ∧ rejectNumber mode h x = some h ∧
    construct h (.numeric test.value) = some (v,u) ∧ collect mode u v test.expected = some e ∧
    collect mode e (.primitive (.text s)) xs = some f ∧ installGetter f = some k ∧
    probe mode k false a = some l ∧ probe mode l true b = some z

theorem from_iff {mode n x test s xs a b z} :
    fromScript mode n x test s xs a b = some z ↔ FromScript mode n x test s xs a b z := by
  constructor
  · intro ok
    obtain ⟨h,ready,rest⟩ := unpack ok
    obtain ⟨t,no,rest⟩ := unpack rest
    cases (rejected_unchanged no).1
    obtain ⟨⟨v,u⟩,boxed,rest⟩ := unpack rest
    obtain ⟨e,one,rest⟩ := unpack rest
    obtain ⟨f,two,rest⟩ := unpack rest
    obtain ⟨k,made,rest⟩ := unpack rest
    obtain ⟨l,p,q⟩ := unpack rest
    exact ⟨_,_,_,_,_,_,_,ready,no,boxed,one,two,made,p,q⟩
  · rintro ⟨_,_,_,_,_,_,_,ready,no,boxed,one,two,made,p,q⟩
    exact repack ready (repack no (repack boxed (repack one (repack two (repack made (repack p q))))))
end JsProof.Test262.IteratorBox
