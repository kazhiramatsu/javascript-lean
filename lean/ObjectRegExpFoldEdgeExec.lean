import ObjectRegExpFoldEdge
import ObjectRegExpFoldExec

/-! The lastIndex protocol and array allocation remain those of the
ordinary folded matcher. Pass one capture slot to commit if needed. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpFold
open Values (Text)
open RegExpCore (AnswerId commit Committed commit_iff)
open RegExpUnit (Ops)
open Outcome (after Follows)

variable {b : Enclosure} {p : Rule} {s : Text}
variable {S : Type}

def runEdge (ops : Ops S) (p : Rule) (b : Enclosure) (h : Heap S) (i : ObjectId) (s : Text) :=
  if supported s then
    after (get ops.getter h i RegExpExec.lastKey (.object i) ops.fuel) fun v t =>
      after (Strings.toNumber ops.strings t v) fun n u => commit ops (p.layout b) s i (p.find b s n) u
  else none

def RanEdge (ops : Ops S) (p : Rule) (b : Enclosure) (h : Heap S) (i : ObjectId) (s : Text)
    (out : Outcome S AnswerId) :=
  Supported s ∧
    Follows (Get ops.getter h i RegExpExec.lastKey (.object i) ops.fuel) (fun v t =>
      Follows (Strings.Coerced ops.strings t v .number ops.strings.codec.asNumber)
        fun n u result => ∃ r, p.Found b s n r ∧ Committed ops (p.layout b) s i r u result) out

variable {ops : Ops S} {h : Heap S} {i : ObjectId}

theorem runEdge_iff : runEdge ops p b h i s = some out ↔ RanEdge ops p b h i s out := by
  rw [runEdge,RanEdge]
  split
  next ok =>
    have small : (p.layout b).captures < Arrays.maxLength := by
      change b.count < Arrays.maxLength
      cases b <;> decide
    rw [and_iff_right (supported_iff.mp ok)]
    refine Outcome.after_iff (fun _ => get_iff.symm) fun _ _ =>
      Outcome.after_iff (fun _ => Strings.coerce_iff) fun n u => ?_
    constructor
    · exact fun eq => ⟨_,find_iff.mp rfl,(commit_iff small).mp eq⟩
    · rintro ⟨r,selected,finish⟩
      rw [find_iff.mpr selected]
      exact (commit_iff small).mpr finish
  next no =>
    constructor
    · intro eq;cases eq
    · exact fun hit => False.elim (no (supported_iff.mpr hit.1))

theorem uniqueEdge (a : RanEdge ops p b h i s x) (b : RanEdge ops p b h i s y) :
    x = y := Option.some.inj ((runEdge_iff.mpr a).symm.trans (runEdge_iff.mpr b))

end JsProof.Objects.RegExpFold
