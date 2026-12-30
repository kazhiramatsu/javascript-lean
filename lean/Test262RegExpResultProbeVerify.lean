import Test262RegExpPairKeys
import Test262CopyHelper

/-! Pinned propertyHelper.js with all three flags explicitly supplied,
an optional undefined value and no restore request. A successful probe
writes, reads, restores the value, deletes the property and checks that
it disappeared. Other cells and the auxiliary state are preserved. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpResultProbe
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open Assignments (ascii)

structure Flags where
  writable : Bool
  enumerable : Bool
  configurable : Bool
  undefinedValue : Bool
  deriving Lean.ToExpr

def trial : Objects.Value → Option Objects.Value
  | .object _ | .primitive .undef => some (.primitive (.text (ascii "unlikelyValue")))
  | .primitive (.text s) =>
    some (.primitive (.text (ascii (if s == ascii "unlikelyValue" then "unlikelyValue2"
      else "unlikelyValue"))))
  | _ => none

def expected (h : World) (f : Flags) (old : Objects.Value) :=
  f.writable && f.enumerable && f.configurable &&
    (!f.undefinedValue || (RegExpIndexView.absentName.check h && decide (old = .undef)))

def verify (h : World) (i : ObjectId) (k : Text) (f : Flags) : Option World := do
  let obj ← h.node i
  let .data old _ _ _ ← obj.own (.string k) | none
  guard (expected h f old)
  let v ← trial old
  CopyScripts.verify h i k old v

structure VerifiedAt (h : World) (i : ObjectId) (k : Text) (f : Flags) (t : World) : Prop where
  flags : f.writable = true ∧ f.enumerable = true ∧ f.configurable = true
  result : ∃ old v, trial old = some v ∧
    (f.undefinedValue = true → RegExpIndexView.absentName.Read h ∧ old = .undef) ∧
    ∀ call, CopyScripts.Probed call h i (.string k) old v t
  state : t.extra = h.extra
  frame : ∀ j, j ≠ i → t.node j = h.node j
  deleted : ∃ before final, h.node i = some before ∧ t.node i = some final ∧
    final.own (.string k) = none ∧
    ∀ q, q ≠ .string k → final.own q = before.own q

theorem verified_at (ok : verify h i k f = some t) : VerifiedAt h i k f t := by
  obtain ⟨o,_,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨d,_,more⟩ := Assign.bind_some_iff.mp more
  cases d with
  | accessor => cases more
  | data old w e c =>
    obtain ⟨_,valid,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨v,chosen,done⟩ := Assign.bind_some_iff.mp more
    obtain ⟨a,undef⟩ := Bool.and_eq_true_iff.mp (GeneratorMeta.guarded valid)
    obtain ⟨b,config⟩ := Bool.and_eq_true_iff.mp a
    obtain ⟨write,enumerable⟩ := Bool.and_eq_true_iff.mp b
    obtain ⟨state,frame,gone⟩ := CopyScripts.verify_frame done
    refine ⟨⟨write,enumerable,config⟩,
      ⟨old,v,chosen,?_,fun call => CopyScripts.verify_sound call done⟩,state,frame,gone⟩
    intro value
    rw [value] at undef
    obtain ⟨read,same⟩ := Bool.and_eq_true_iff.mp undef
    exact ⟨RegExpMatch.Lookup.read read,of_decide_eq_true same⟩

end JsProof.Test262.RegExpResultProbe
