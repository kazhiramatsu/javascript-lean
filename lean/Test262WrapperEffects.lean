import Test262WrapperToPrimitive

/-! The write to a provider variable changes the result of the next
getter without replacing the getter. Non-callable values consume one
getter increment. A throw-only replacement preserves that increment. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Wrappers
open Objects Conversion

def accessed (h : World) (f : Field) :=
  record (record h (.read f.key)) (.increment (.gets f))

def Installed (h : World) (i : ObjectId) (f : Field) :=
  ∃ owner, Search (record h (.read f.key)) i f.key 3
    (some ⟨owner,.accessor (some f.getter) none false true⟩)

theorem access (ok : safe h = true) (found : Installed h i f) :
    read h i f.key = some (.normal ((provider h f).returned f),accessed h f) := by
  obtain ⟨_,whereFound⟩ := found
  refine read_iff.mpr ⟨ok,_,whereFound,?_⟩
  cases f <;> exact .getter

theorem counter_effect (h : World) (f g : Field) :
    count (.gets f) (accessed h f).extra.log = count (.gets f) h.extra.log + 1 ∧
    count (.calls g) (accessed h f).extra.log = count (.calls g) h.extra.log := by
  change count (.gets f) (.increment (.gets f) :: .read f.key :: h.extra.log) = _ ∧
    count (.calls g) (.increment (.gets f) :: .read f.key :: h.extra.log) = _
  simp only [count,ite_true,reduceCtorEq,ite_false,Nat.zero_add]
  exact ⟨Nat.add_comm _ _,True.intro⟩

theorem skips_provider (ok : safe h = true) (found : Installed h i f)
    (missing : provider h f = .null ∨ provider h f = .undef) :
    Attempts ops h i f.key (.normal none,accessed h f) := by
  refine .skipped (access ok found) ?_
  rcases missing with left|right
  · rw [left];rfl
  · rw [right];rfl

theorem fail_call (ok : safe h = true) (active : h.extra.active = some (i,x))
    (failed : provider h f = .fail) :
    call h (.object f.thrower) (.object i) [] =
      some (.throwValue (.object failureId),record h (.invoked f.thrower)) := by
  rw [call,active]
  dsimp only [Option.bind,Bind.bind]
  rw [ite_eq_left ⟨ok,rfl⟩]
  cases f with
  | valueOf => cases x <;> rw [dispatch,failed] <;> rfl
  | toString =>
    rw [dispatch,failed]
    cases provider h .valueOf <;> cases x <;> rfl

theorem throw_keeps_get (ok : safe h = true) (found : Installed h i f)
    (room : safe (accessed h f) = true) (active : h.extra.active = some (i,x))
    (failed : provider h f = .fail) :
    Attempts ops h i f.key
      (.throwValue (.object failureId),record (accessed h f) (.invoked f.thrower)) := by
  have readBack := access ok found
  rw [failed] at readBack
  have still : provider (accessed h f) f = .fail := by
    cases f <;> exact failed
  have called := fail_call room (x:=x) (i:=i) active still
  have good : ops.callable (accessed h f) (Body.fail.returned f) = true := by
    cases f <;> rfl
  exact .called readBack good called

end JsProof.Test262.Wrappers
