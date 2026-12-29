import Test262TypedRABMapSpeciesRun

/-!
Each entry in the pinned roster is either an intrinsic typed array
constructor or the helper's empty subclass. The local declaration
introduces a further prototype in either case. Evaluate both short-
circuit instanceof tests against these links and apply typeof to
the current cell, which may itself be undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABMapSpecies
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Image extent)
open IteratorResizeCallback (atIndex concrete normalize emitted)
open IteratorStable (Rule Writes empty)
open TypedArrays.Callback (Plan Traversal)
open ArrayCallback (Invocation Trail Event)
open TypedSpecies (resultId)
open TypedRABCallback (value Stored stored)

def shape (e : Element) (derived : Bool) : GeneratorMeta.World :=
  let base := IteratorResizeCallback.shape e true
  if derived then
    let (k,h) := base.heap.allocate {prototype:=some 6}
    {base with heap:=h.setNode 7 {prototype:=some k}}
  else base

def response (h : GeneratorMeta.World) : Option V := do
  let .object k ← h.read "BigInt64Array" | none
  if ← h.instanceTest (.object 7) k then return emitted true 0
  let .object j ← h.read "BigUint64Array" | none
  return emitted (← h.instanceTest (.object 7) j) 0

theorem zero (e : Element) (derived : Bool) :
    response (shape e derived) = some (emitted (format e).big 0) := by
  cases derived
  · exact IteratorResizeCallback.typed_zero e true .undef
  · cases e <;> kernel_rfl

def collect (h : GeneratorMeta.World) (x : V) :=
  if h.typeof x = "bigint" then (ForOf.Resize.observed x).map Datum.number
  else match x with
    | .primitive v => some v
    | _ => none

theorem normalized (h : GeneratorMeta.World) (r : Scenario) (big : Bool) (i : Nat) :
    collect h (load r big i) = normalize (load r big i) := by
  unfold load atIndex
  split
  · cases big <;> rfl
  · rfl

theorem seen {r : Scenario} {e : Element} {le : Bool} {b : Block}
    (updated : Image e le r.after b) (i : Nat) :
    load r (format e).big i = (concrete r.view e le b i).getD .undef := by
  rw [IteratorResizeCallback.projected updated];rfl

def Record (r : Scenario) (e : Element) (le : Bool) (b : Block) (i : Nat) : Event :=
  let v := (concrete r.view e le b i).getD .undef
  ⟨i,.normal (some v),some ⟨.object callback,.undef,[v,ArrayCallback.indexValue i,.object 0]⟩⟩

theorem actual {r : Scenario} {e : Element} {le : Bool} {b : Block} {out : Trail State}
    (updated : Image e le r.after b) (done : Execution r (format e).big out) :
    out.events = (List.range 4).map (Record r e le b) := by
  rw [done.calls]
  have same (xs : List Nat) :
      xs.map (event r (format e).big) = xs.map (Record r e le b) := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.map_cons,List.map_cons,ih,event,Record,seen updated]
  exact same _
end JsProof.Test262.TypedRABMapSpecies
