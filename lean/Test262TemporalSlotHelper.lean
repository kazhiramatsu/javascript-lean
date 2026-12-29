import Test262TemporalSlotAction

/-!
A callback sees a fresh initialized object for each of the five helper
fixtures. The helper's private constructor allocations are presented in
first-use order. The callback grammar cannot refer to the private array
or any of the other four objects.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSlot
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open TemporalTypes (Bag Part)
open GeneratorMeta (V key ascii)
open TemporalRound (Held Created)
open TemporalInvalid (Op)

variable {S : Type}

/-- Each protected argument and its pair of getter identities are
fresh and become unreachable to future callbacks except through the
helper's private array. The world retains the preceding objects. -/
inductive Walk (strict : Bool) (r : Realm) (p : Program) :
    List Input → World S → World S → Prop where
  | done {w : World S} : Walk strict r p [] w w
  | cons {w t z : World S} :
      TemporalConstruct.Input.Valid a x →
      Definitions (r.prototype x.family) g h →
      Tagged r (create r x w) x i g h →
      Action strict r p i g h (create r x w) t →
      Walk strict r p tail t z → Walk strict r p (a::tail) w z

theorem walk {r : Realm} {p : Program} {w : World S} {items : List Input}
    (strict : Bool) (live : Live r p.site w) (clean : TemporalTypes.Clean r w)
    (ok : check p = true) (valid : items.all usable = true) :
    ∃ z, Walk strict r p items w z ∧ w.extendsHeap z := by
  induction items generalizing w with
  | nil => exact ⟨_,.done,World.unchanged _⟩
  | cons a tail ih =>
    rw [List.all_cons,Bool.and_eq_true] at valid
    obtain ⟨x,built,has⟩ := chosen valid.1
    obtain ⟨tag,ext⟩ := fresh r w (of_decide_eq_true has)
    obtain ⟨t,callback,step⟩ := run strict (live.preserved ext) (clean.preserved ext) tag ok
    have first := World.append ext step
    obtain ⟨z,later,tz⟩ := ih (live.preserved first) (clean.preserved first) valid.2
    exact ⟨z,.cons (TemporalConstruct.valid built) (definitions _ _ _) tag callback later,
      World.append first tz⟩

def Verified (strict : Bool) (p : Program) :=
  p.site.target.Listed ∧
    ∀ (S : Type) (r : Realm) (w : World S), Live r p.site w → TemporalTypes.Clean r w →
      ∃ z, Walk strict r p fixtures w z ∧ w.extendsHeap z

theorem verified {p} (ok : check p = true) (strict : Bool) : Verified strict p := by
  have pass := ok
  unfold check at pass
  simp only [Bool.and_eq_true] at pass
  have accepted := pass.1.1.1.1
  exact ⟨TemporalBuiltin.listed accepted,fun _ _ _ live clean => walk strict live clean ok prepared⟩

open TemporalInvalid.Example (world realm live)

theorem realized {p strict} (h : Verified strict p) :
    ∃ r, ∃ w z : World Unit, Live r p.site w ∧ TemporalTypes.Clean r w ∧
      Walk strict r p fixtures w z ∧ w.extendsHeap z := by
  have clean : TemporalTypes.Clean realm (world p.site) := ⟨{},rfl,rfl,fun _ => rfl⟩
  obtain ⟨z,actions,ext⟩ := h.2 _ _ _ (live p.site) clean
  exact ⟨_,_,_,live p.site,clean,actions,ext⟩

end JsProof.Test262.TemporalSlot
