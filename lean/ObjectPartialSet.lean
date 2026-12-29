import ObjectPartialGet

/-! Ordinary [[Set]] with the same total-completion characterization.
The setter result itself is ignored, while mutations, exceptions and
a missing callback are distinguished. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.PartialAccess

variable {S : Type}

def write (p : Calls? S) (h : Heap S) (k : Key) (v recv : Value) :
    Option Descriptor → Option (Outcome S Bool)
  | some (.accessor _ (some fn) _ _) =>
    (p fn recv [v] h).map (Outcome.map (fun _ => true))
  | d => writeDescriptor ok h k v recv d

def set (p : Calls? S) (h : Heap S) (i : ObjectId) (k : Key) (v recv : Value) (fuel : Nat) :=
  (search h i k fuel).bind fun hit => write p h k v recv (hit.map Found.descriptor)

variable {p : Calls? S} {h : Heap S} {i : ObjectId} {k : Key} {v recv : Value}
    {fuel : Nat} {out : Outcome S Bool}

theorem write_iff {d} : write p h k v recv d = some out ↔
    ∀ f, writeDescriptor (complete p f) h k v recv d = some out := by
  cases d with
  | none => exact ⟨fun eq _ => eq,fun all => all ok⟩
  | some d =>
    cases d with
    | data _ w _ _ => cases w <;> exact ⟨fun eq _ => eq,fun all => all ok⟩
    | accessor getter fn e c =>
      cases fn with
      | none => exact ⟨fun eq _ => eq,fun all => all ok⟩
      | some fn =>
        change (p fn recv [v] h).map (Outcome.map (fun _ => true)) = some out ↔
          ∀ f : Calls S, some (Outcome.map (fun _ => true)
            ((p fn recv [v] h).getD (f fn recv [v] h))) = some out
        cases p fn recv [v] h with
        | some value => exact ⟨fun eq _ => eq,fun all => all ok⟩
        | none =>
          refine ⟨fun eq => (by cases eq),?_⟩
          intro all
          have bad := (all ok).trans (all error).symm
          cases bad

theorem set_iff : set p h i k v recv fuel = some out ↔
    ∀ f, Set (complete p f) h i k v recv fuel out := by
  unfold set
  cases found : search h i k fuel with
  | none =>
    refine ⟨fun eq => (by cases eq),?_⟩
    intro all
    have impossible := Objects.set_iff.mp (all ok)
    rw [Objects.set,found] at impossible
    cases impossible
  | some hit =>
    change write p h k v recv (hit.map Found.descriptor) = some out ↔ _
    rw [write_iff]
    constructor
    · intro all f
      apply Objects.set_iff.mpr
      rw [Objects.set,found]
      exact all f
    · intro all f
      have eq := Objects.set_iff.mp (all f)
      rw [Objects.set,found] at eq
      exact eq

theorem setter {owner fn getter e c}
    (found : search h i k fuel = some (some ⟨owner,.accessor getter (some fn) e c⟩)) :
    set p h i k v recv fuel = some out ↔
      (p fn recv [v] h).map (Outcome.map (fun _ => true)) = some out := by
  rw [set,found]
  exact Iff.rfl

end JsProof.Objects.PartialAccess
