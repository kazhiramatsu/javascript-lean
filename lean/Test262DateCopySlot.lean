import Test262DatePrecisionReceiver

/-!
For a single argument the constructor inspects [[DateValue]] before
ToPrimitive. The ordinary conversion path remains a parameter and
can have arbitrary effects or abrupt completion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateCopy
open Objects Objects.Dates
open GeneratorMeta (V)
open DatePrecision (Ready realm Visible)
open DateRounding (clip)

abbrev Fallback (S : Type) := V → World S → Step S Epoch

def select (other : Fallback S) (v : V) (w : World S) : Step S Epoch :=
  match w.slot v with
  | some (_,e) => some (.normal (clip e),w)
  | none => other v w

variable {w : World S} {i : ObjectId} {e : Epoch} {v : V}

theorem bypass_iff :
    (∀ other, select other v w = some (.normal e,w)) ↔
      ∃ i before, w.slot v = some (i,before) ∧ clip before = e := by
  constructor
  · intro all
    have hit := all (fun _ _ => none)
    cases s : w.slot v with
    | none => rw [select,s] at hit; cases hit
    | some pair =>
      obtain ⟨j,x⟩ := pair
      rw [select,s] at hit
      cases hit
      exact ⟨j,x,rfl,rfl⟩
  · rintro ⟨j,x,h,rfl⟩ other
    rw [select,h]

theorem stable (valid : e.Valid) : clip e = e := by
  cases e with
  | invalid => rfl
  | finite n => exact ite_eq_left valid

structure Copied (w : World S) (i : ObjectId) (e : Epoch) (j : ObjectId) (t : World S) : Prop where
  bypass : ∀ other, select other (.object i) w = some (.normal e,w)
  result : DateRealm.Created realm w e j t
  fresh : i ≠ j
  old : t.internal i = some e
  read : Visible t j e

theorem copy {o} (pre : Ready w) (old : w.heap.node i = some o)
    (slot : w.internal i = some e) (valid : e.Valid) : ∃ j t, Copied w i e j t := by
  have bypass : ∀ other, select other (.object i) w = some (.normal e,w) := by
    apply bypass_iff.mpr
    refine ⟨i,e,?_,stable valid⟩
    rw [World.slot,slot]
    rfl
  obtain ⟨j,t,obj⟩ := DateRealm.create pre.active valid
  have diff : i ≠ j := by
    intro eq
    rw [eq,obj.fresh] at old
    cases old
  exact ⟨j,t,bypass,obj,diff,(obj.extendsOld.2 _ _ old).2.trans slot,
    DatePrecision.visible (pre.keep obj.extendsOld) obj.holds⟩

end JsProof.Test262.DateCopy
