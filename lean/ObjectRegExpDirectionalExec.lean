import ObjectRegExpDirectionalSearch

/-! The standard entry and commit stages are those of RegExpCore.
Specialize them only at the support check and selected matcher.
Unsupported flag combinations yield no modeled completion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

namespace JsProof.Objects.RegExpDirections
open Values (Text)
open RegExpCore (Cursor Matcher Continue Forward Before Repeat)
open RegExpContext (Modes Mark consume consume_iff)

open RegExpCore (AnswerId commit Committed commit_iff)
open RegExpUnit (Ops)
open Outcome (after Follows)

def supported (p : Rule) (s : Text) :=
  decide (s.length ≤ ArraySearch.limit ∧ p.count < Arrays.maxLength) &&
    (!p.modes.fold || (uniform s && p.body.foldable))

variable {p : Rule} {s : Text}

variable {S : Type}

def run (ops : Ops S) (p : Rule) (h : Heap S) (i : ObjectId) (s : Text) :=
  if supported p s then
    after (get ops.getter h i RegExpExec.lastKey (.object i) ops.fuel) fun v t =>
      after (Strings.toNumber ops.strings t v) fun n u => commit ops p.header s i (p.search s n) u
  else none

def Executed (ops : Ops S) (p : Rule) (h : Heap S) (i : ObjectId) (s : Text)
    (out : Outcome S AnswerId) :=
  supported p s = true ∧
    Follows (Get ops.getter h i RegExpExec.lastKey (.object i) ops.fuel) (fun v t =>
      Follows (Strings.Coerced ops.strings t v .number ops.strings.codec.asNumber)
        fun n u result => ∃ r, p.Selected s n r ∧ Committed ops p.header s i r u result) out

variable {ops : Ops S} {h : Heap S} {i : ObjectId}

theorem run_iff : run ops p h i s = some out ↔ Executed ops p h i s out := by
  rw [run,Executed]
  split
  next ok =>
    have small := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).2
    rw [and_iff_right ok]
    refine Outcome.after_iff (fun _ => get_iff.symm) fun _ _ =>
      Outcome.after_iff (fun _ => Strings.coerce_iff) fun n u => ?_
    constructor
    · exact fun eq => ⟨_,search_iff.mp rfl,(commit_iff small).mp eq⟩
    · rintro ⟨r,selected,finish⟩
      rw [search_iff.mpr selected]
      exact (commit_iff small).mpr finish
  next no =>
    constructor
    · intro eq;cases eq
    · exact fun hit => False.elim (no hit.1)

theorem unique (a : Executed ops p h i s x) (b : Executed ops p h i s y) :
    x = y := Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

end JsProof.Objects.RegExpDirections
