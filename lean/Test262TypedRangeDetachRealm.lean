import Test262TypedRangeDetachShape

/-!
The .buffer read and host detachment do not change typed layout.
The optional Object.setPrototypeOf operates on the ordinary prototype
edges in a separate projection. Neither operation can manufacture a
new viewed buffer.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRangeDetach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot exactCell)
open TypedArrayResize (format)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Ranges (Request Plan Ops Runs prepare live original)
open TypedSetGate (isBig)
open ArrayRange (Copy)

open TypedRange (operations Lookup method filler copy_lookup fill_lookup Roster roster)
open TypedArraySetup (tracks plan perform maximum selected_mutable Detached)
open TypedArrays (Capacity validate)

abbrev Memory := Heap Nat

def hookHolder : Object :=
  ({prototype:=some 0} : Object).put Conversion.valueOfKey (.fresh (.object callback))

/-- This projection includes only the edges followed by ordinary
prototype mutation, plus the valueOf descriptors used by the cast.
The dense indexed slots live in DenseInput. -/
def start : Memory :=
  ⟨[{}, {prototype:=some 0}, {prototype:=some 1}, {prototype:=some 0},
    {prototype:=some 3}, {prototype:=some 4}, {}, hookHolder],0⟩

def detached (h : Memory) : Memory := {h with extra:=h.extra + 1}

def switched : Memory :=
  Prototypes.replace (detached start) typed {prototype:=some 4} (some array)

theorem reparented :
    Prototypes.Modified (detached start) typed (some array) (.normal true,switched) :=
  Prototypes.set_sound rfl

theorem same_state :
    switched.extra = 1 ∧ switched.node typed = some {prototype:=some array} ∧
    switched.node array = start.node array := ⟨rfl,rfl,rfl⟩

def result (hook : Hook) : Memory := if hook.change then switched else detached start

def call (hook : Hook) : Calls Nat := fun fn self args h =>
  if fn = callback ∧ self = .object holder ∧ args = [] then
    let t := detached h
    if hook.change then
      match Prototypes.set t typed (some array) with
      | some (.normal true,u) => (.normal (num hook.result),u)
      | _ => (.throwValue .undef,t)
    else (.normal (num hook.result),t)
  else (.throwValue .undef,h)

def coercion (hook : Hook) : Conversion.Operations Nat where
  get h i k := get (call hook) h i k (.object i) h.nodes.length
  callable _ v := decide (v = .object callback)
  call h v self args := do
    let .object i := v | none
    return call hook i self args h

def available (p : Program) (h : Memory) :=
  if h.extra = 0 then some p.count else none

def machine (p : Program) := operations (available p) (coercion p.hook) false

def capacity (p : Program) (e : Element) (h : Memory) : Capacity :=
  if h.extra = 0 then .live (room p.count e) else .detached

def Represents (p : Program) (e : Element) (f : Factory) :=
  ∀ h, (machine p).check h =
    ((layout p.count e f).record (capacity p e h)).length

theorem represented {p : Program} {e : Element} {f : Factory}
    (ok : Prepared p.count e f) : Represents p e f := by
  intro h
  change available p h = _
  unfold available capacity
  by_cases attached : h.extra = 0
  · rw [ite_eq_left attached,ite_eq_left attached]
    exact ok.length.symm
  · rw [ite_eq_right attached,ite_eq_right attached]
    rfl

theorem hook_result (hook : Hook) :
    Conversion.Exotic.Converts (coercion hook) Symbols.Constant.toPrimitive.id start
      (some .number) (.object holder) (.normal (num hook.result),result hook) := by
  obtain ⟨change,n⟩ := hook
  cases change <;> exact Conversion.Exotic.run_iff.mp rfl

theorem after_hook (p : Program) :
    (machine p).check (result p.hook) = none := by
  change available p (result p.hook) = _
  unfold result
  cases p.hook.change <;> rfl

theorem no_plan {p : Program} (failure : Runs (machine p) start p.request
    (.typeError,result p.hook)) (plan : Plan) (t : Memory) :
    ¬ Runs (machine p) start p.request (.normal plan,t) := by
  intro success
  have eq := Option.some.inj ((TypedArrays.Ranges.runs_iff.mpr failure).symm.trans
    (TypedArrays.Ranges.runs_iff.mpr success))
  cases eq
end JsProof.Test262.TypedRangeDetach
