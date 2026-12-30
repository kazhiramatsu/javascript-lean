import ObjectIntlDigitsAccess

/-!
Get and the per-option conversion boundary have independent event
positions. Ordinary calls use the actual options object as receiver.
Absent/subsequent data are checked, not silently discarded.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Digits.Sequence
variable {S : Type}

abbrev Reply := String → Value
abbrev Convert (S : Type) := Heap S → String → Value → Option (Heap S)

def stay : Convert S := fun h _ _ => some h

def run (call : Calls S) (apply : Convert S) (id : ObjectId) (expected : Reply) :
    List String → Heap S → Option (Heap S)
  | [],h => some h
  | k::ks,h => do
    let (.normal value,t) ← get call h id (Options.field k) (.object id) 2 | none
    guard (value = expected k)
    run call apply id expected ks (← apply t k value)

inductive Trace (call : Calls S) (apply : Convert S) (id : ObjectId) (expected : Reply) :
    List String → Heap S → Heap S → Prop where
  | done : Trace call apply id expected [] h h
  | next : Get call h id (Options.field key) (.object id) 2 (.normal (expected key),t) →
      apply t key (expected key) = some u →
      Trace call apply id expected rest u z →
      Trace call apply id expected (key::rest) h z

theorem traced {call : Calls S} {apply : Convert S} {id expected ks h z}
    (ok : run call apply id expected ks h = some z) :
    Trace call apply id expected ks h z := by
  induction ks generalizing h with
  | nil => cases ok; exact .done
  | cons k ks ih =>
    rw [run] at ok
    obtain ⟨⟨out,t⟩,got,ok⟩ := Assign.bind_some_iff.mp ok
    cases out with
    | typeError | throwValue => cases ok
    | normal v =>
      by_cases eq : v = expected k
      · subst v
        dsimp only at ok
        rw [guard,ite_eq_left rfl] at ok
        change (apply t k (expected k)).bind _ = some z at ok
        obtain ⟨u,step,rest⟩ := Assign.bind_some_iff.mp ok
        exact .next (get_iff.mpr got) step (ih rest)
      · dsimp only at ok
        rw [guard,ite_eq_right eq] at ok
        cases ok

theorem execute {call : Calls S} {apply : Convert S} {id expected ks h z}
    (ok : Trace call apply id expected ks h z) :
    run call apply id expected ks h = some z := by
  induction ok with
  | done => rfl
  | next got step _ ih =>
    rw [run]
    refine Assign.bind_some_iff.mpr ⟨_,get_iff.mp got,?_⟩
    dsimp only
    rw [guard,ite_eq_left rfl]
    refine Assign.bind_some_iff.mpr ⟨(),rfl,?_⟩
    exact Assign.bind_some_iff.mpr ⟨_,step,ih⟩

end JsProof.Objects.Intl.Digits.Sequence
