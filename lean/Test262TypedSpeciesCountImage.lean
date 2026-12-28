import Test262TypedSpeciesRegionArgsCapture
import Test262CallbackValue
import ObjectArraySearchProbe

/-!
Use the common typed traversal to compute map outputs and the private
filter list. The callback observes only its first argument. Its implicit
this binding cannot affect these bodies. Numeric addition refuses
inexact sums and the equality branch uses IsStrictlyEqual.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpeciesCount
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method checks logInit
  expected binding index logTest ret close)

open TypedArrays.Species (Arguments Produced)
open TypedArrayStates (Layout)
open TypedArrayFamily (Family)
open TypedCallback (Parts compatible)
open TypedCallback.Read (nat create)
open SpeciesConstructor (ctorKey Selected)
open TypedArrays (Witness)
open TypedSpecies (Input Memory Edit Site Failure Changed Began Complete request kept
  sourceBuffer outputBuffer resultId original selection initial)
open TypedSpecies.Read (ctor box species define input literal endAll endPass)
open TypedArrays.Species (Sufficient)
open TypedSpecies (customId symbol)
open TypedArraySetup (tracks)
open TypedArrays.Species (number)
open TypedSpeciesRegionArgs (capture stored installed)
open TypedSpeciesDefault (fresh fresh_length emit produced transferable Writes returned)
open DataViews (Bytes zeros)

inductive Body where
  | give (value : Datum)
  | equal (value : Datum)
  | add (value : Datum)
  deriving Repr, Lean.ToExpr

def add : Datum → Datum → Option Datum
  | .number x,.number y => do return .number (← CallbackScripts.exactAdd x y)
  | .big x,.big y => some (.big (x+y))
  | _,_ => none

def Body.answer (d : Datum) : Body → Option Datum
  | .give x => some x
  | .equal x => some (.flag (ArraySearch.equal .indexOf (.primitive d) (.primitive x)))
  | .add x => TypedSpeciesCount.add d x

inductive Operation where
  | mapping (fn : Body)
  | keeping (fn : Body)
  | slice (first : Nat)
  deriving Repr, Lean.ToExpr

def Operation.lookup : Operation → TypedSpecies.Op
  | .mapping _ => .map .undef
  | .keeping _ => .filter .undef
  | .slice _ => .slice

def invoke (fn : Body) (h : TypedCallback.Memory) (call : Invocation) :
    Option (Outcome TypedCallback.Log V) := do
  guard (decide (call.callback = .object callbackId))
  let .primitive d::_ := call.args | none
  return (.normal (.primitive (← fn.answer d)),h)

def plan (a : Input) (m : Method) (fn : Body) : TypedCallback.Machine :=
  let q := TypedCallback.machine a.base false (TypedSpecies.constant m .undef)
  {q with hooks:={q.hooks with invoke:=invoke fn,emit:=emit a.family}}

def collect (a : Input) (m : Method) (fn : Body) : Option Column := do
  let result ← (plan a m fn).run TypedCallback.initial
  guard (decide (result.result = .normal (.object TypedCallback.sinkId)))
  let xs := result.heap.extra.writes.reverse
  guard (decide (if m = .map then xs.length = a.cells.length else xs.length ≤ a.cells.length))
  return xs

def Collected (a : Input) (m : Method) (fn : Body) (k : Element) (f : Factory)
    (le : Bool) (mem : Bytes) (xs : Column) :=
  let q := plan a m fn
  ∃ out, TypedArrays.Callback.Traversal q TypedCallback.initial q.loop.begin 0 out ∧
    out.result = .normal (.object TypedCallback.sinkId) ∧
    out.heap.extra.writes.reverse = xs ∧
    (if m = .map then xs.length = a.cells.length else xs.length ≤ a.cells.length) ∧
    (∀ event ∈ out.events, event.index < a.cells.length ∧
      event.slot = .normal (some ((a.sample.snapshot k f le mem).value event.index)))

variable {a : Input} {k : Element} {f : Factory} {le : Bool} {mem : Bytes}
    {m : Method} {fn : Body} {xs : Column}

theorem collected (ok : a.valid = true) (ready : Prepared a.sample k f le mem)
    (ran : collect a m fn = some xs) : Collected a m fn k f le mem xs := by
  obtain ⟨out,run,rest⟩ := unpack ran
  obtain ⟨_,answer,tail⟩ := unpack rest
  obtain ⟨_,bound,last⟩ := unpack tail
  cases last
  have trace := (TypedArrays.Callback.checked (q:=plan a m fn) (TypedSpecies.small ok) run).1
  refine ⟨out,trace,of_decide_eq_true (guarded answer),rfl,of_decide_eq_true (guarded bound),?_⟩
  intro event seen
  obtain ⟨h,pos,s,x,inside,got,rfl⟩ := TypedArrays.Callback.visited trace seen
  have hit := TypedArrays.Callback.in_bounds inside
  have read := TypedCallback.readback (p:=a.base) (strict:=false)
    (c:=TypedSpecies.constant m .undef) (h:=h) ready _ hit
  cases got.symm.trans read
  exact ⟨hit,rfl⟩

def image (a : Input) : Operation → Option Column
  | .mapping fn => collect a .map fn
  | .keeping fn => collect a .filter fn
  | .slice start => some (a.cells.drop start)

inductive Image (a : Input) (k : Element) (f : Factory) (le : Bool) (mem : Bytes) :
    Operation → Column → Prop where
  | mapping {fn : Body} {xs : Column} : Collected a .map fn k f le mem xs → Image a k f le mem (.mapping fn) xs
  | keeping {fn : Body} {xs : Column} : Collected a .filter fn k f le mem xs → Image a k f le mem (.keeping fn) xs
  | slice : Image a k f le mem (.slice start) (a.cells.drop start)

theorem computed (ok : a.valid = true) (ready : Prepared a.sample k f le mem)
    (ran : image a op = some xs) : Image a k f le mem op xs := by
  cases op with
  | mapping fn => exact .mapping (collected ok ready ran)
  | keeping fn => exact .keeping (collected ok ready ran)
  | slice n => cases ran;exact .slice
end JsProof.Test262.TypedSpeciesCount
