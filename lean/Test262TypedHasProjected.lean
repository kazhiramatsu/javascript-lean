import Test262TypedHasDispatch
import Test262TypedWindow
import Test262TypedOwnResizeObserve
import ObjectPrototypeExotic

/-!
Use separate compact ordinary and byte projections. The ordinary
receiver's address is 0, linked below to the constructor's live view.
The native shared prototype owns subarray. All other names are fresh.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedHas
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness Capacity)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (Request Built factories tracks)
open TypedArrayIndex (Snapshot Classified)
open Proxies
open KeyedTable.Read (take word datum text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding family same finish nat)
open TypedWindow (Roster roster)
open Assignments (ascii)

structure Invocation where
  fn : ObjectId
  self : V
  args : List V

abbrev H := Heap (List Invocation)

def projected (e : Element) (f : Factory) (le : Bool) (data : DataViews.Bytes) : Snapshot :=
  let req := Request.via 1
  let w := (req.layout e f).record (.live (req.capacity e))
  ⟨{w with id:=0},le,data⟩

theorem live (e : Element) (f : Factory) (le : Bool) (data : DataViews.Bytes) :
    (projected e f le data).record.length = some 1 := by
  let req := Request.via 1
  have fits := TypedArraySetup.in_bounds (q:=req) (kind:=e) rfl f
  change ((req.layout e f).record (.live (req.capacity e))).length = _
  rw [TypedArrayStates.Layout.record,TypedArrays.live_length fits]
  change some ((if tracks f then none else some 1).getD ((1*e.bytes-0)/e.bytes)) = _
  rw [Nat.sub_zero,Nat.mul_div_cancel _ e.positive]
  cases tracks f <;> rfl

def foo := key "foo"
def bar := key "bar"
def sub := key "subarray"
def high := key "42"
def val : V := .primitive (.number (.ofNat 42))

def shared : Object := {prototype:=some 3,properties:=[(sub,.data (.object 7) true false true)]}
def concrete : Object := {prototype:=some 2}
def base : Object := {prototype:=some 1}
def handler : Object := {prototype:=some 3,properties:=[(key "has",.fresh (.object 6))]}

def start : H := ⟨[base,concrete,shared,{},{},handler,{},{}],[]⟩

def first := start.setNode 2 (shared.put foo (.fresh val))
def polluted := first.setNode 2 ((shared.put foo (.fresh val)).put high (.fresh (flag true)))
def installed := polluted.setNode 1 (concrete.put bar (.fresh val))

def Put (h : H) (i : Nat) (k : Key) (x : V) (t : H) :=
  ∀ fn, Objects.Set fn h i k x (.object i) 4 (.normal true,t)

theorem additions : Put start 2 foo val first ∧ Put first 2 high (flag true) polluted ∧
    Put polluted 1 bar val installed ∧ Put installed 1 bar val installed := by
  refine ⟨fun _ => set_iff.mpr rfl,fun _ => set_iff.mpr rfl,
    fun _ => set_iff.mpr rfl,fun _ => set_iff.mpr rfl⟩

def close (h : H) (k : Key) (b : Bool) :=
  ∃ hit, Search h 0 k 4 hit ∧ hit.isSome = b

def Valid (a : Snapshot) := a.record.id = 0 ∧ a.record.length = some 1

def inherited (a : Snapshot) (k : Key) (b : Bool) :=
  Classified k .ordinary ∧ close installed k b ∧ TypedArrayIndex.has a installed k 4 = some b

theorem from_ordinary {a : Snapshot} {k : Key} {b : Bool}
    (size : Valid a) (tag : Classified k .ordinary)
    (seen : (search installed 0 k 4).map Option.isSome = some b) : inherited a k b := by
  obtain ⟨hit,found,yes⟩ := Assign.map_some seen
  have reached := search_iff.mpr found
  refine ⟨tag,⟨hit,reached,yes⟩,TypedArrayIndex.has_iff.mpr ⟨hit,.ordinary tag ?_,yes⟩⟩
  rw [size.1]
  exact reached

set_option exponentiation.threshold 2200 in
theorem outside {a : Snapshot} (size : Valid a) :
    Classified high (.numeric (.ofNat 42)) ∧
    (search installed 0 high 4).isSome = true ∧
    search installed 0 high 4 = some (some ⟨2,.fresh (flag true)⟩) ∧
    TypedArrayIndex.has a installed high 4 = some false := by
  have tag : Classified high (.numeric (.ofNat 42)) := by
    apply TypedArrayIndex.classified_iff.mp
    decide +kernel
  refine ⟨tag,rfl,rfl,(TypedArrayIndex.missing (a:=a) tag ?_ installed 4).2.1⟩
  refine TypedArrayIndex.absent_iff.mpr fun i valid => ?_
  have asNumber : ByteConversions.integer (.number (.ofNat 42)) = some (.ofNat 42) := by decide +kernel
  cases Option.some.inj (asNumber.symm.trans (ByteConversions.integer_iff.mpr valid.exact))
  obtain ⟨n,eq,lt⟩ := valid.bound
  cases Option.some.inj (size.2.symm.trans eq)
  exact (show ¬42 < 1 by decide) lt

structure Inherits (a : Snapshot) : Prop where
  sharedWrite : Put start 2 foo val first
  numericWrite : Put first 2 high (flag true) polluted
  newCtor : Put polluted 1 bar val installed
  laterFactory : Put installed 1 bar val installed
  subarray : inherited a sub true
  goodFoo : inherited a foo true
  goodBar : inherited a bar true
  missing : inherited a (key "baz") false
  skipped : search installed 0 high 4 = some (some ⟨2,.fresh (flag true)⟩)
  highIndex : TypedArrayIndex.has a installed high 4 = some false

theorem inherits {a : Snapshot} (size : Valid a) : Inherits a := by
  obtain ⟨x,y,z,u⟩ := additions
  obtain ⟨_,_,found,miss⟩ := outside size
  refine ⟨x,y,z,u,?_,?_,?_,?_,found,miss⟩
  all_goals exact from_ordinary size (TypedArrayIndex.classified_iff.mp rfl) rfl
end JsProof.Test262.TypedHas
