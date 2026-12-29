import ObjectRules

/-! Ordinary [[Get]] with a partial model for user code. Successful
observations are exactly the outcomes shared by every total extension.
In particular an unmodeled getter cannot be mistaken for a TypeError. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.PartialAccess

abbrev Calls? (S : Type) := ObjectId → Value → List Value → Heap S → Option (Outcome S Value)

variable {S : Type}

def complete (p : Calls? S) (fallback : Calls S) : Calls S :=
  fun fn recv args h => (p fn recv args h).getD (fallback fn recv args h)

def ok : Calls S := fun _ _ _ h => (.normal .undef,h)
def error : Calls S := fun _ _ _ h => (.typeError,h)

def read (p : Calls? S) (h : Heap S) (recv : Value) :
    Option Descriptor → Option (Outcome S Value)
  | some (.accessor (some fn) _ _ _) => p fn recv [] h
  | d => some (readDescriptor ok h recv d)

def get (p : Calls? S) (h : Heap S) (i : ObjectId) (k : Key) (recv : Value) (fuel : Nat) :=
  (search h i k fuel).bind fun hit => read p h recv (hit.map Found.descriptor)

variable {p : Calls? S} {h : Heap S} {i : ObjectId} {k : Key} {recv : Value}
    {fuel : Nat} {out : Outcome S Value}

theorem read_iff {d} : read p h recv d = some out ↔
    ∀ f, readDescriptor (complete p f) h recv d = out := by
  cases d with
  | none =>
    exact ⟨fun eq _ => Option.some.inj eq,fun all => congrArg some (all ok)⟩
  | some d =>
    cases d with
    | data =>
      exact ⟨fun eq _ => Option.some.inj eq,fun all => congrArg some (all ok)⟩
    | accessor fn setter e c =>
      cases fn with
      | none =>
        exact ⟨fun eq _ => Option.some.inj eq,fun all => congrArg some (all ok)⟩
      | some fn =>
        change p fn recv [] h = some out ↔
          ∀ f : Calls S, (p fn recv [] h).getD (f fn recv [] h) = out
        cases p fn recv [] h with
        | some value =>
          exact ⟨fun eq _ => Option.some.inj eq,fun all => congrArg some (all ok)⟩
        | none =>
          refine ⟨fun eq => (by cases eq),?_⟩
          intro all
          have bad := (all ok).trans (all error).symm
          cases bad

theorem get_iff : get p h i k recv fuel = some out ↔
    ∀ f, Get (complete p f) h i k recv fuel out := by
  unfold get
  cases found : search h i k fuel with
  | none =>
    refine ⟨fun eq => (by cases eq),?_⟩
    intro all
    have impossible := Objects.get_iff.mp (all ok)
    rw [Objects.get,found] at impossible
    cases impossible
  | some hit =>
    change read p h recv (hit.map Found.descriptor) = some out ↔ _
    rw [read_iff]
    constructor
    · intro all f
      apply Objects.get_iff.mpr
      rw [Objects.get,found]
      exact congrArg some (all f)
    · intro all f
      have eq := Objects.get_iff.mp (all f)
      rw [Objects.get,found] at eq
      exact Option.some.inj eq

theorem getter {owner fn setter e c}
    (found : search h i k fuel = some (some ⟨owner,.accessor (some fn) setter e c⟩)) :
    get p h i k recv fuel = some out ↔ p fn recv [] h = some out := by
  rw [get,found]
  exact Iff.rfl

end JsProof.Objects.PartialAccess
