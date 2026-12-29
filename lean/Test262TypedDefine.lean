import Test262TypedDefineLoop
import Test262TypedDefineRead

/-!
Tie each source to its helper roster, descriptor actions and visible
property assertions in both strict and sloppy Script execution.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedDefine
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot Classified Sample Prepared)
open TypedArraySetup (Request Built tracks factories)
open KeyedTable.Read (take word datum text Reader Atom)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding family same finish)
open TypedWindow (Environment)
open DescriptorScripts (Probe)

open TypedRange (Sequence sequence)

def verify (area : Area) (p : Program) :=
  (area.accepts p.style && decide (p.family ≠ .all)) &&
  (if p.style.loop then groups p.family else preserves p.family p.style (key "foo"))

def Body (p : Program) (e : Element) (f : Factory) :=
  if p.style.loop then Repeated p.family e f
  else Observed p.family p.style (key "foo") e f

def Passed (area : Area) (p : Program) :=
  area.accepts p.style = true ∧ ∀ flags : Features, Environment flags → ∀ half,
    Sequence (fun f => Visits (fun e => Body p e f) (p.family.elements half)) (selected p.style flags)

theorem verified {area : Area} {p : Program} (ok : verify area p = true) : Passed area p := by
  obtain ⟨read,ran⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨shape,family⟩ := Bool.and_eq_true_iff.mp read
  have k := of_decide_eq_true family
  refine ⟨shape,fun flags env half => sequence fun f used =>
    TypedArrayFamily.visits_iff.mpr fun e ctor => ?_⟩
  unfold Body
  split
  · rename_i yes
    have fixed : p.style.onlyFixed = true := by
      cases p with
      | mk _ s => cases s <;> first | rfl | cases yes
    rw [ite_eq_left yes] at ran
    rw [selected,fixed] at used
    exact repeated k env ctor used ran
  · rename_i no
    rw [ite_eq_right no] at ran
    have name : available p.style (key "foo") := by rw [available,ite_eq_right no]
    exact observed k env ctor used name ran

def Pass (area : Area) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse area ts = some p ∧ Passed area p

theorem passBoth {area : Area} {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse area ts = some p)
    (checked : verify area p = true) (mode : Bool) : Pass area mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedDefine
