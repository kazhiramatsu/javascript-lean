import ObjectTypedRegion

/-!
A successful span contains only live in-bounds bytes. Failure
preserves any state effects at the last completed operation. The
wrong alignment preempts length coercion, whereas even a detached
buffer is checked only after a supplied length has been converted.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Region
open Values

variable {S : Type} {p : Input S} {i : ObjectId} {h t u : S} {out : Output S}
  {start n : Nat} {count : Option Nat} {w : Witness}

theorem finish_iff :
    finish p i start count h = out ↔ Checked p i start count h out := by
  constructor
  · rintro rfl
    rw [finish]
    cases observed : p.observe h with
    | detached => exact .detached observed
    | live size =>
      dsimp only
      cases seen : extent p.element p.fixed start size count with
      | error why => exact .failed observed (extent_iff.mp seen)
      | ok n => exact .success observed (extent_iff.mp seen)
  · intro deriv
    cases deriv with
    | detached observed => rw [finish,observed]
    | failed observed shape | success observed shape =>
      rw [finish,observed];dsimp only;rw [extent_iff.mpr shape]

theorem after_iff (aligned : start % p.element.bytes = 0) :
    afterOffset p i start h = out ↔ Counted p i start h out := by
  rw [afterOffset,ite_eq_right (fun no => no aligned)]
  constructor
  · rintro rfl
    cases source : p.count with
    | none => exact .omitted source (finish_iff.mp rfl)
    | some conv =>
      dsimp only
      cases answer : conv h with
      | mk r t =>
        cases r with
        | error e => exact .abrupt source answer
        | ok n => exact .supplied source answer (finish_iff.mp rfl)
  · intro deriv
    cases deriv with
    | omitted source checked => rw [source];exact finish_iff.mpr checked
    | abrupt source answer => rw [source];dsimp only;rw [answer]
    | supplied source answer checked =>
      rw [source];dsimp only;rw [answer];exact finish_iff.mpr checked

theorem run_iff : run p i h = out ↔ Constructed p i h out := by
  constructor
  · rintro rfl
    rw [run]
    cases offset : p.offset h with
    | mk r t =>
      cases r with
      | error why => exact .abrupt offset
      | ok start =>
        by_cases good : start % p.element.bytes = 0
        · exact .aligned offset good ((after_iff good).mp rfl)
        · dsimp only
          rw [afterOffset,ite_eq_left good]
          exact .misaligned offset good
  · intro rule
    cases rule with
    | abrupt off => rw [run,off]
    | misaligned off bad => rw [run,off];dsimp only;rw [afterOffset,ite_eq_left bad]
    | aligned off good next => rw [run,off];exact (after_iff good).mpr next

theorem Constructed.unique {other : Output S} (a : Constructed p i h out)
    (b : Constructed p i h other) : out = other := (run_iff.mpr a).symm.trans (run_iff.mpr b)

structure Valid (p : Input S) (i : ObjectId) (t : S) (w : Witness) : Prop where
  identity : w.id = i
  kind : w.view.element = p.element
  backing : w.view.buffer = p.buffer
  capacity : w.capacity = p.observe t
  aligned : w.view.offset % p.element.bytes = 0
  bounded : w.outOfBounds = false
  live : ∃ bytes, p.observe t = .live bytes ∧ w.view.Fits bytes

theorem Checked.valid (done : Checked p i start count h (.ok w,t))
    (aligned : start % p.element.bytes = 0) : Valid p i t w := by
  cases done with
  | success observed shape =>
    exact ⟨rfl,rfl,rfl,observed.symm,aligned,live_iff.mpr (shape.safe _),_,observed,shape.safe _⟩

theorem Constructed.valid (done : Constructed p i h (.ok w,t)) : Valid p i t w := by
  cases done with
  | aligned _ good next =>
    cases next with
    | omitted _ done | supplied _ _ done => exact done.valid good

theorem wrong_alignment (off : p.offset h = (.ok start,t)) (bad : start % p.element.bytes ≠ 0)
    (i : ObjectId) : run p i h = (.error .misaligned,t) :=
  run_iff.mpr (.misaligned off bad)

theorem length_exception (off : p.offset h = (.ok start,t)) (good : start % p.element.bytes = 0)
    (present : p.count = some convert) (throws : convert t = (.error cause,u)) (i : ObjectId) :
    run p i h = (.error (.length cause),u) :=
  run_iff.mpr (.aligned off good (.abrupt present throws))

theorem post_conversion_detach (off : p.offset h = (.ok start,t)) (good : start % p.element.bytes = 0)
    (present : p.count = some convert) (ok : convert t = (.ok n,u))
    (gone : p.observe u = .detached) (i : ObjectId) :
    run p i h = (.error .detached,u) :=
  run_iff.mpr (.aligned off good (.supplied present ok (.detached gone)))

end JsProof.Objects.TypedArrays.Region
