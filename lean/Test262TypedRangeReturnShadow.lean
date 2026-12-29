import Test262TypedRangeReturnFinish

/-!
A separate length projection is used only for descriptor checks.
The inherited method names and prototype edges are disjoint from
all three accessor installations. An ordinary read of length in
the control would invoke the poisoned getter.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRangeReturn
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

open TypedCallbackLength (Shadow Installation installation)
open TypedColumn (Writes Normalized)
open TypedRange (bounded)
open TypedRangeDetach (Prepared ready active)
open DataViews (History Admits replay)

open TypedCallbackLength (ownBase concrete parent installed chain)
open Properties (Applied)
open Assign (lengthKey)

def Stable (o t : Object) :=
  t.prototype = o.prototype ∧ t.own (key "copyWithin") = o.own (key "copyWithin") ∧
  t.own (key "fill") = o.own (key "fill") ∧ t.own (key "constructor") = o.own (key "constructor")

theorem stable {o t : Object} {d : Properties.Fields} (changed : Applied o lengthKey d t) :
    Stable o t :=
  ⟨changed.frame.1,changed.frame.2.2 _ (by decide),changed.frame.2.2 _ (by decide),
    changed.frame.2.2 _ (by decide)⟩

structure Poisoned (e : Element) : Prop where
  own : Installation e .poisoned false
  frame : Stable (ownBase e) (installed e .poisoned false)
  ctor : ∃ t, Applied (concrete e) lengthKey (Shadow.poisoned.fields 1) t ∧ Stable (concrete e) t
  base : ∃ t, Applied parent lengthKey (Shadow.poisoned.fields 2) t ∧ Stable parent t

theorem poisoned (e : Element) : Poisoned e := by
  have own := installation e .poisoned false
  obtain ⟨ctor,_,base⟩ := chain e .poisoned
  exact ⟨own,stable own.applied,⟨_,ctor,stable ctor⟩,⟨_,base,stable base⟩⟩

def Method (request : Request) (l : Layout) (c : Capacity) :=
  match request with
  | .copyWithin .. => Lookup "copyWithin" method l c
  | .fill .. => Lookup "fill" filler l c

def Final (r : Row) (k : Family) (w : Witness) :=
  ∃ plan t, Runs (machine k w.length) (start r.expect.before) r.request (.normal plan,t) ∧
    t.extra = r.expect.after ∧
    ∀ le, ∃ log mem, Writes w le 0 (r.data.values k) (r.data.values k) [] log ∧
      Returned w le log plan (.object w.id) mem ∧ Readback w le mem r.expect

def Row.passed (r : Row) (k : Family) (e : Element) (f : Factory) :=
  let selected := r.data.choose f
  let w := active r.data.size e selected
  Prepared r.data.size e selected ∧
  Method r.request (TypedRangeDetach.layout r.data.size e selected) w.capacity ∧
  (r.data.values k).length = r.data.size ∧ Final r k w

theorem row {r : Row} {k : Family} {e : Element} {f : Factory}
    {flags : Features} {half : Bool} (ok : r.check k = true)
    (seen : e ∈ k.elements half) (visit : f ∈ factories .mutable flags) : r.passed k e f := by
  obtain ⟨basic,out⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨source,_⟩ := Bool.and_eq_true_iff.mp basic
  obtain ⟨bounds,data⟩ := Bool.and_eq_true_iff.mp source
  obtain ⟨single,small⟩ := of_decide_eq_true bounds
  have built := ready (e:=e) small (chosen r.data visit)
  let w := active r.data.size e (r.data.choose f)
  refine ⟨built,?_,values_size _ _,?_⟩
  · cases r.request with
    | fill => exact fill_lookup _ _
    | copyWithin => exact copy_lookup _ _
  cases answer : prepare (machine k (some r.data.size)) (start r.expect.before) r.request with
  | none => rw [answer] at out;cases out
  | some pair =>
    rw [answer] at out
    obtain ⟨status,t⟩ := pair
    cases status with
    | normal plan =>
      obtain ⟨counter,matched⟩ := Bool.and_eq_true_iff.mp out
      refine ⟨plan,t,?_,of_decide_eq_true counter,fun le => ?_⟩
      · rw [built.length]
        exact TypedArrays.Ranges.runs_iff.mp answer
      obtain ⟨log,wrote⟩ := (known single seen data).written (w:=w) le 0 []
      obtain ⟨mem,done,observed⟩ :=
        finish (w:=w) single seen rfl built.length (wrote.valid (fun _ no => by cases no)) matched le
      exact ⟨log,mem,wrote,done,observed⟩
    | _ => cases out
end JsProof.Test262.TypedRangeReturn
