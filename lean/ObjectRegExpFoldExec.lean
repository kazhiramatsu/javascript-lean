import ObjectRegExpFold
import ObjectRegExpExecute

/-! The one-unit-per-character proof makes every admitted input a
valid indexed code-point string in both Unicode modes. The shared
RegExpBuiltinExec completion handles abrupt Get, ToLength and Set
and allocates the match array with the original text and indices. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpFold
open Values (Text Number)
open RegExpCore (AnswerId commit Committed commit_iff)
open RegExpUnit (Ops)
open Outcome (after Follows)
open Strings.Iteration (split)
open RegExpUnicode (points offset)

structure Supported (s : Text) : Prop where
  alphabet : admits s = true
  size : s.length ≤ ArraySearch.limit
  codepoints : points (split s) = s
  positions : ∀ i, i ≤ s.length → offset (split s) i = i

def supported (s : Text) := admits s && decide (s.length ≤ ArraySearch.limit)

theorem supported_iff : supported s = true ↔ Supported s := by
  rw [supported,Bool.and_eq_true_iff,decide_eq_true_iff]
  exact ⟨fun ⟨a,b⟩ => ⟨a,b,unchanged a,fun _ bound => exact_offset a bound⟩,
    fun h => ⟨h.alphabet,h.size⟩⟩

variable {p : Rule} {s : Text}
variable {S : Type}

def run (ops : Ops S) (p : Rule) (h : Heap S) (i : ObjectId) (s : Text) :=
  if supported s then
    after (get ops.getter h i RegExpExec.lastKey (.object i) ops.fuel) fun v t =>
      after (Strings.toNumber ops.strings t v) fun n u => commit ops p.header s i (p.search s n) u
  else none

def Executed (ops : Ops S) (p : Rule) (h : Heap S) (i : ObjectId) (s : Text)
    (out : Outcome S AnswerId) :=
  Supported s ∧
    Follows (Get ops.getter h i RegExpExec.lastKey (.object i) ops.fuel) (fun v t =>
      Follows (Strings.Coerced ops.strings t v .number ops.strings.codec.asNumber)
        fun n u result => ∃ r, p.Selected s n r ∧ Committed ops p.header s i r u result) out

variable {ops : Ops S} {h : Heap S} {i : ObjectId}

theorem run_iff : run ops p h i s = some out ↔ Executed ops p h i s out := by
  rw [run,Executed]
  split
  next ok =>
    have small : p.header.captures < Arrays.maxLength := by change 0 < Arrays.maxLength;decide
    rw [and_iff_right (supported_iff.mp ok)]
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
    · exact fun hit => False.elim (no (supported_iff.mpr hit.1))

theorem unique (a : Executed ops p h i s x) (b : Executed ops p h i s y) :
    x = y := Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

end JsProof.Objects.RegExpFold
