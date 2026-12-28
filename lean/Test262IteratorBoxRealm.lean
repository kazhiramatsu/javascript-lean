import Test262IteratorBoxRead
import ObjectDefineOwn
import ObjectExoticPrimitive

/-!
Boxed numbers and strings remember their primitive in the shared
heap. Number valueOf is brand-sensitive. The dedicated Number iterator
method binds this in the actual mode, performs ToPrimitive with the
number hint, shifts by zero and evaluates the pure yield loop.
The loop has no mutation visible outside its activation.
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

open Symbols (Constant)
open IteratorStream (globalId finiteProto)
open IteratorFrom (stringProto stringFn)

def numberProto := IteratorFrom.initial.nodes.length
def numberValue := numberProto+1
def numberEntries := numberProto+2
def textGetter := numberProto+3

def numberObject : Object := {prototype := some root,properties :=
  [(Conversion.valueOfKey,hidden numberValue)]}

def initial : Memory :=
  {IteratorFrom.initial with nodes := IteratorFrom.initial.nodes ++ [numberObject,func,func,func]}

def install (h : Memory) : Option Memory := do
  let (.normal .true,z) ← set (IteratorFrom.call {}) h numberProto iteratorKey
    (.object numberEntries) (.object numberProto) h.nodes.length | none
  return z

theorem installed {h z} (ok : install h = some z) :
    Objects.Set (IteratorFrom.call {}) h numberProto iteratorKey (.object numberEntries)
      (.object numberProto) h.nodes.length (.normal true,z) := by
  obtain ⟨⟨exit,t⟩,ran,rest⟩ := unpack ok
  cases exit with
  | normal b =>
    cases b with
    | true => cases rest;exact Objects.set_iff.mpr ran
    | false => cases rest
  | _ => cases rest

def prototype : V → Option ObjectId
  | .primitive (.text _) => some stringProto
  | .primitive (.number _) => some numberProto
  | _ => none

def remember (s : Cell) (id : ObjectId) : V → Cell
  | .primitive v => {s with data := {s.data with sequences := (id,[v])::s.data.sequences}}
  | _ => {s with data := {s.data with invalid := true}}

def box := Assign.freshBox prototype remember

def construct (h : Memory) (x : Literal) : Option (V × Memory) := do
  let (.normal i,t) ← box h (.primitive x.value) | none
  return (.object i,t)

theorem constructed {h x v t} (ok : construct h x = some (v,t)) :
    ∃ i o, v = .object i ∧ Assign.wrapper prototype (.primitive x.value) = some o ∧
      h.node i = none ∧ t.node i = some o ∧ (data t).sequences.lookup i = some [x.value] := by
  obtain ⟨⟨exit,u⟩,ran,rest⟩ := unpack ok
  cases exit with
  | normal i =>
    cases rest
    unfold box Assign.freshBox at ran
    obtain ⟨o,built,eq⟩ := unpack ran
    cases eq
    refine ⟨_,_,rfl,built,h.allocate_fresh o,h.node_allocate _,?_⟩
    change ((h.nodes.length,[x.value])::(data h).sequences).lookup h.nodes.length = some [x.value]
    have same : (h.nodes.length == h.nodes.length) = true := Nat.beq_refl _
    rw [List.lookup_cons,same]
  | _ => cases rest

def valueOf (h : Memory) (self : V) : Option Response := do
  let .object i := self | none
  let obj ← h.node i
  guard (decide (obj.prototype = some numberProto))
  let [.number n] ← (data h).sequences.lookup i | none
  return (.normal (.primitive (.number n)),h)

def coercions : Conversion.Operations Cell where
  get := fun h i k => get (IteratorFrom.call {}) h i k (.object i) h.nodes.length
  callable := fun _ fn => decide (fn = .object numberValue)
  call := fun h fn self args => do
    guard (decide (fn = .object numberValue) && args.isEmpty)
    valueOf h self

set_option exponentiation.threshold 4096

def shifted (x : Number) := Compound.ArithmeticNumber.run x (.ofNat 0) .ushr

theorem shifted_eq (x : Number) :
    shifted x = some (.ofNat (Compound.ArithmeticNumber.unsigned x)) := by
  rw [shifted,Compound.ArithmeticNumber.run]
  rfl

def generate (strict : Bool) (h : Memory) (self : V) : Option Response := do
  let (receiver,t) ← ArrayCallback.bindThis box globalId strict h self
  let (.normal (.primitive (.number x)),u) ← Conversion.Exotic.run coercions
    Constant.toPrimitive.id t (some .number) receiver | none
  let limit ← shifted x
  let xs ← IteratorStream.loop true limit 24 (.ofNat 0)
  let (v,z) := IteratorStream.create u finiteProto xs
  return (.normal v,z)

theorem generated {strict h self out} (ok : generate strict h self = some out) :
    ∃ receiver t x u xs v z,
      ArrayCallback.BindsThis box globalId h strict self receiver t ∧
      Conversion.Exotic.Converts coercions Constant.toPrimitive.id t (some .number) receiver
        (.normal (.primitive (.number x)),u) ∧
      IteratorStream.Yields true (.ofNat (Compound.ArithmeticNumber.unsigned x)) (.ofNat 0) xs ∧
      IteratorStream.create u finiteProto xs = (v,z) ∧ out = (.normal v,z) := by
  obtain ⟨⟨receiver,t⟩,bound,rest⟩ := unpack ok
  obtain ⟨⟨exit,u⟩,hit,rest⟩ := unpack rest
  cases exit with
  | normal v =>
    cases v with
    | primitive d =>
      cases d with
      | number x =>
        obtain ⟨n,shift,rest⟩ := unpack rest
        rw [shifted_eq] at shift
        cases shift
        obtain ⟨xs,ran,eq⟩ := unpack rest
        cases eq
        exact ⟨_,_,_,_,_,_,_,ArrayCallback.bindThis_iff.mp bound,Conversion.Exotic.run_iff.mp hit,
          IteratorStream.loop_sound ran,rfl,rfl⟩
      | _ => cases rest
    | _ => cases rest
  | _ => cases rest
end JsProof.Test262.IteratorBox
