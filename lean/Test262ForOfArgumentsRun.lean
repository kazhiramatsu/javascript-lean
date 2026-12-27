import Test262ForOfArgumentsBody

/-!
Executable and relational arguments iteration. The budget is exactly
the number of actuals because all intervening writes preserve length.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Arguments
def run (call : Call) : Nat → Nat → Frame → Option (List Visit × Frame)
  | 0,_,f => some ([],f)
  | n+1,i,f => do
    let r ← visit call i f
    let tail ← run call n (i+1) r.2
    pure (r.1 :: tail.1,tail.2)

/-- An array iterator in value mode over an arguments object. Every
transition checks the current own length property, including the final
done result. A mapped write or indexed update may change data. -/
inductive Walk (c : Call) (limit : Nat) : Nat → Frame → List Visit → Frame → Prop
  | stop {f : Frame} : f.Length limit → Walk c limit limit f [] f
  | next {f : Frame} : f.Length limit → i < limit → Visited c i f v g →
      Walk c limit (i+1) g xs t → Walk c limit i f (v::xs) t

theorem run_sound {c count i f xs t n}
    (actual : run c count i f = some (xs,t))
    (len : f.Length n) (bounded : i+count = n) : Walk c n i f xs t := by
  induction count generalizing i f xs with
  | zero =>
    cases actual
    change i = n at bounded
    subst i
    exact .stop len
  | succ count ih =>
    rw [run] at actual
    obtain ⟨⟨v,g⟩,hv,actual⟩ := GeneratorMeta.unpack actual
    obtain ⟨⟨ys,t'⟩,rest,actual⟩ := GeneratorMeta.unpack actual
    cases actual
    have step := visited_iff.mp hv
    have depth : (i+1) + count = n := by
      rw [Nat.add_assoc,Nat.add_comm 1]; exact bounded
    have lt : i < n := depth ▸ Nat.le_add_right (i+1) count
    exact .next len lt step (ih rest (step.length len) depth)

theorem Walk.complete {c n i f xs t} (h : Walk c n i f xs t) :
    i + xs.length = n ∧ run c xs.length i f = some (xs,t) ∧ t.Length n := by
  induction h with
  | stop len => exact ⟨rfl,rfl,len⟩
  | next _ _ step _ ih =>
    obtain ⟨count,rest,len⟩ := ih
    refine ⟨?_,?_,len⟩
    · rw [Nat.add_assoc,Nat.add_comm 1] at count
      exact count
    · rw [List.length_cons,run]
      exact Objects.Assign.bind_some_iff.mpr ⟨_,visited_iff.mpr step,
        Objects.Assign.bind_some_iff.mpr ⟨_,rest,rfl⟩⟩

def execute (p : Program) : Option (List Visit × Frame) :=
  run p.invocation p.invocation.actuals.length 0 p.begin

abbrev History (p : Program) := Walk p.invocation p.invocation.actuals.length 0 p.begin

theorem history_iff {p xs t} : execute p = some (xs,t) ↔ History p xs t := by
  constructor
  · intro h
    exact run_sound h (initial_length ..) (Nat.zero_add _)
  · intro h
    obtain ⟨count,rest,_⟩ := h.complete
    rw [Nat.zero_add] at count
    unfold execute
    rw [← count]
    exact rest

theorem History.unique {p xs ys f g} (a : History p xs f) (b : History p ys g) :
    xs = ys ∧ f = g := by
  cases (history_iff.mpr a).symm.trans (history_iff.mpr b)
  exact ⟨rfl,rfl⟩

end JsProof.Test262.ForOf.Arguments
