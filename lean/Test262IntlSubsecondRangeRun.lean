import Test262IntlSubsecondRangeRead

/-!
Bind the same separator to all templates and expected arrays.
The conclusion quantifies over arbitrary separator strings, arbitrary
eligible range pattern policies and the complete check order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSubsecondRange
open Values Objects


open Intl.Subsecond
open Intl.Subsecond.Range
open IntlSubsecond (settings)
open Intl.Options (ascii)
open Intl.NumberSpan (Item render)

def answer (x y : Stamp) (s : Setting) (parts : Bool) :=
  if parts then Answer.parts (rows x y s)
  else .text (message x y s)

def expected (p : Program) (ss : List Setting) : Pairs :=
  ss.map fun s => (answer p.x p.y s p.parts,answer p.x p.z s p.parts)

def verify (p : Program) :=
  p.x.valid && p.y.valid && p.z.valid && decide (p.expected = expected p (settings false))

def Clipped (x y : Stamp) (parts : Bool) :=
  ∀ {slots : Intl.Slots} {owner}, slots owner Intl.Service.dateTime.name = true →
    ∀ codec proto, Intl.DateClip.pair slots owner (ops x.instant y.instant codec) proto heap
      (.object 0) (.object 4) parts = some (.normal (x.instant,some y.instant),heap)

theorem clipped {x y : Stamp} (a : Ready x) (b : Ready y) (parts : Bool) :
    Clipped x y parts :=
  fun hit codec proto => pair a.date.valid b.date.valid hit codec proto parts

inductive Checked (sep : Text) (x y : Stamp) (s : Setting) : Bool → Answer → Prop where
  | whole {m : Message} : (∀ r, PolicyFits r s → render (actual r x y s sep) = m.apply sep) →
      Checked sep x y s false (.text m)
  | parts {ps : List Cell} : (∀ r, PolicyFits r s → actual r x y s sep = ps.map (Cell.apply sep) ∧
      Zipped (actual r x y s sep)) → Checked sep x y s true (.parts ps)

theorem checked (sep x y s parts) : Checked sep x y s parts (answer x y s parts) := by
  cases parts with
  | false => exact .whole (fun _ fit => rendered fit ..)
  | true => exact .parts (fun _ fit => ⟨pattern fit ..,rangeZip fit ..⟩)

inductive Checks (sep : Text) (p : Program) : List Setting → Pairs → Prop where
  | done : Checks sep p [] []
  | step : Initialized s → Checked sep p.x p.y s p.parts a →
    Checked sep p.x p.z s p.parts b → Checks sep p ss out →
    Checks sep p (s::ss) ((a,b)::out)

theorem checks (sep p ss) : Checks sep p ss (expected p ss) := by
  induction ss with
  | nil => exact .done
  | cons s ss ih => exact .step (initialized s) (checked ..) (checked ..) ih

def probe := [("dateStyle",Value.primitive (.text (ascii "short")))]

structure Passed (p : Program) : Prop where
  start : instant 1 = some (.ofNat 86400000)
  finish : instant 366 = some (.ofNat 31622400000)
  read : Intl.DateAccess.Visited probe
  window : Intl.DateClip.Returned true (.ofNat 86400000) (some (.ofNat 31622400000))
    (86400000,some 31622400000)
  extract : ∀ {xs : List Item} {sep : Text}, xs.length ≤ Arrays.maxLength →
    find xs = some sep → Discovered xs sep
  dates : Ready p.x ∧ Ready p.y ∧ Ready p.z
  receivers : ∀ proto fn h, Intl.DateAccess.Received proto fn h
  rejected : p.parts = true → Rejected 0 ∧ Rejected 4
  primary : Clipped p.x p.y p.parts
  secondary : Clipped p.x p.z p.parts
  feasible : ∀ s period, PolicyFits (examplePolicy s period) s
  cases : ∀ sep, Checks sep p (settings false) p.expected

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  have x := ready ok.1.1.1
  have y := ready ok.1.1.2
  have z := ready ok.1.2
  exact ⟨times.1,times.2.1,Intl.DateAccess.visited probe,times.2.2,
    discovered,⟨x,y,z⟩,Intl.DateAccess.received,fun _ => invalid,clipped x y _,clipped x z _,
    feasible,fun sep => ok.2.symm ▸ checks sep p _⟩

end JsProof.Test262.IntlSubsecondRange
