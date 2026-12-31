import ObjectIntlSpeedSpacingExpansion

/-!
Strings admitted by the host are bounded independently of their
actual contents. This proves that the intermediate template values
fit in an ECMAScript string even with non-ASCII or empty gaps.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.SpeedSpacing
open Values (Text)
open Speed

structure Fits (n : Nat) (s : Text) : Prop where
  valid : Text.Valid s
  size : s.length ≤ n

theorem Fits.append {a b n m} (s : Fits n a) (t : Fits m b) : Fits (n+m) (a++b) :=
  ⟨Text.valid_append.mpr ⟨s.valid,t.valid⟩,by rw [List.length_append]; exact Nat.add_le_add s.size t.size⟩

structure Admitted (sp : Spacing) : Prop where
  leading : Fits 64 sp.before
  trailing : Fits 64 sp.after

theorem Admitted.project {sp : Spacing} (valid : Admitted sp) (w : Width) : Admitted (gaps w sp) := by
  cases w with
  | long => exact valid
  | short | narrow => exact ⟨⟨fun _ h => (nomatch h),Nat.zero_le _⟩,valid.trailing⟩

theorem fragments (l w x) :
    Fits 3 (bmp (headLabel l w)) ∧ Fits 6 (bmp (bodyText x)) ∧ Fits 7 (bmp (footLabel l w)) := by
  obtain ⟨a,b,c⟩ := decoded l w x
  refine ⟨⟨Text.quoted_valid a,?_⟩,⟨Text.quoted_valid c,?_⟩,⟨Text.quoted_valid b,?_⟩⟩
  · cases l <;> cases w <;> decide
  · cases x <;> decide
  · cases l <;> cases w <;> decide

theorem representable (l w x) {sp : Spacing} (valid : Admitted sp) :
    Text.Representable (rendered (Place.locale l) .speed w x sp) := by
  rw [expand]
  obtain ⟨left,mid,right⟩ := fragments l w x
  obtain ⟨a,b⟩ := valid.project w
  have all := (((left.append a).append mid).append b).append right
  exact ⟨all.valid,Nat.le_trans all.size (by decide)⟩

end JsProof.Objects.Intl.SpeedSpacing
