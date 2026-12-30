import Test262RegExpPastEndStates

/-! A lastIndex beyond the subject leaves no candidates to try.
Execute the inherited exec on an actual matcher and use the strict
reset theorem to connect the failure to the next heap. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpPastEnd
open Objects
open Values (Text Number)
open StringScripts (World State getter)
open RegExpExec (execKey lastKey)
open RegExpCore (Code)
open RegExpTemplate (text)
open ArraySearch (toLength truncate)
open RegExpSteps (ops)

def Before (p : Site) (h : World) (v : Number) :=
  Get getter h p.id lastKey (.object p.id) 3 (.normal (number v),h) ∧
    Get getter h p.id execKey (.object p.id) 3
      (.normal (.object StringMatchIterator.builtinExec),h)

def Reset (p : Site) (h t : World) :=
  RegExpCore.Written ops p.id 0 h (.normal true,t)

structure Miss (p : Site) (s : Text) (v : Number) (h t : World) : Prop where
  targets : Before p h v
  passed : s.length < toLength (truncate v)
  normal : RegExpCore.Executed ops p.code h p.id s (.normal none,t)
  method : RegExpCore.exec ops slots h (.object p.id) (text s) = some (.normal none,t)
  write : Reset p h t

theorem miss {v : Number} {s : Text} {p : Site} {h t : World}
    (short : Text.Representable s) (above : s.length < toLength (truncate v))
    (reads : Before p h v) (writes : Reset p h t) : Miss p s v h t := by
  have supported : RegExpCore.supported p.code s = true := by
    apply Bool.and_eq_true_iff.mpr
    exact ⟨decide_eq_true ⟨short.2,show 0 < Arrays.maxLength by decide⟩,rfl⟩
  have high : s.length < p.code.start v := by
    rw [RegExpCore.Code.start,ite_eq_left (compiled p).2.2]
    exact above
  have valid := RegExpCore.reset_beyond high writes
  have numeric : Strings.toNumber ops.strings h (number v) = some (.normal v,h) := rfl
  have executed : RegExpCore.Executed ops p.code h p.id s (.normal none,t) :=
    ⟨supported,.normal reads.1 (.normal (Strings.coerce_iff.mp numeric) ⟨none,valid⟩)⟩
  exact ⟨reads,above,executed,(RegExpCore.exec_iff (compiled p).2.1).mpr
    (.normal (Strings.coerce_iff.mp (Strings.Composition.as_text short ops.strings h)) executed),writes⟩

def Assigned (p : Site) (v : Number) (h t : World) :=
  Objects.Set getter h p.id lastKey (number v) (.object p.id) 3 (.normal true,t)

theorem global (tail : List Object) (a b c v : Number) :
    Assigned .g v (realm tail a b c) (realm tail v b c) ∧
    Before .g (realm tail v b c) v ∧ Reset .g (realm tail v b c) (realm tail .posZero b c) :=
  ⟨set_iff.mpr rfl,⟨get_iff.mpr rfl,get_iff.mpr rfl⟩,set_iff.mpr rfl⟩

theorem sticky (tail : List Object) (a b c v : Number) :
    Assigned .y v (realm tail a b c) (realm tail a v c) ∧
    Before .y (realm tail a v c) v ∧ Reset .y (realm tail a v c) (realm tail a .posZero c) :=
  ⟨set_iff.mpr rfl,⟨get_iff.mpr rfl,get_iff.mpr rfl⟩,set_iff.mpr rfl⟩

theorem both (tail : List Object) (a b c v : Number) :
    Assigned .gy v (realm tail a b c) (realm tail a b v) ∧
    Before .gy (realm tail a b v) v ∧ Reset .gy (realm tail a b v) (realm tail a b .posZero) :=
  ⟨set_iff.mpr rfl,⟨get_iff.mpr rfl,get_iff.mpr rfl⟩,set_iff.mpr rfl⟩

end JsProof.Test262.RegExpPastEnd
