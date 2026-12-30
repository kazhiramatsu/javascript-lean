import ObjectRegExpEntry
import ObjectRegExpStrictReset

/-! Both a miss and a hit of a stateful RegExp write lastIndex.
A non-writable own Number data property forces the same abrupt
completion at this point for either search outcome. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpCore
open Values (Text Number)
open RegExpUnit (Ops)
open RegExpReset (Barrier)
open Strings.Composition (text)

variable {S : Type} {ops : Ops S} {h : Heap S} {i : ObjectId}
  {n : Number} {s : Text} {p : Code} {slots : Slots}

theorem readonly_execution (fuel : 0 < ops.fuel)
    (stateful : p.stateful = true) (allowed : supported p s = true)
    (data : Barrier h i (.primitive (.number n))) :
    Executed ops p h i s (.typeError,h) := by
  obtain ⟨o,e,c,node,own⟩ := data
  obtain ⟨m,size⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt fuel)
  have read : Get ops.getter h i RegExpExec.lastKey (.object i) ops.fuel
      (.normal (.primitive (.number n)),h) := by
    rw [size]; exact ⟨_,.own node own,.data⟩
  have failed : Written ops i (last (p.seek s n)) h (.normal false,h) := by
    unfold Written
    rw [size]; exact ⟨_,.own node own,.readonly⟩
  exact ⟨allowed,.normal read (.normal (.value (Conversion.Exotic.run_iff.mp rfl) rfl)
    ⟨_,seek_iff.mp rfl,readonly stateful failed s⟩)⟩

theorem readonly_exec (slot : slots i = some p) (argument : Text.Representable s)
    (fuel : 0 < ops.fuel) (stateful : p.stateful = true) (allowed : supported p s = true)
    (data : Barrier h i (.primitive (.number n))) :
    exec ops slots h (.object i) (text s) = some (.typeError,h) :=
  (exec_iff slot).mpr (.normal (Strings.coerce_iff.mp
    (Strings.Composition.as_text argument ops.strings h))
    (readonly_execution fuel stateful allowed data))

theorem readonly_test (slot : slots i = some p) (argument : Text.Representable s)
    (fuel : 0 < ops.fuel) (stateful : p.stateful = true) (allowed : supported p s = true)
    (data : Barrier h i (.primitive (.number n)))
    (lookup : RegExpExec.Read (dispatch ops slots fn) h i RegExpExec.execKey
      (.normal (.object fn),h)) :
    RegExpUnit.test (dispatch ops slots fn) h (.object i) (text s) = some (.typeError,h) := by
  rw [test_agrees argument slot lookup,readonly_exec slot argument fuel stateful allowed data]
  rfl

end JsProof.Objects.RegExpCore
