import FlowAsyncElementsStore

/-! Store-only fragments are sequenced without forgetting the
    intermediate heap, even if the next command observes no value. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncElementsComposition
open Values Objects Classes Classes.ClassFlow
open Flow (Runs)

variable {A : Type} {h u : Store} {code : ProgramStep Unit} {out : Option Store}

theorem Updates.done : Updates (.done ()) h (some h) := by
  intro t
  rw [Runs.done_iff,and_iff_right rfl,Option.some.injEq]

theorem Updates.blocked {msg : String} : Updates (.blocked msg) h none := by
  intro t
  constructor <;> intro bad <;> cases bad

theorem Updates.read {k : Store → ProgramStep Unit} (ok : Updates (k h) h out) :
    Updates (.read k) h out := by
  intro t
  exact Runs.read_iff.trans ok

theorem Updates.write (ok : Updates code u out) : Updates (.write u code) h out := by
  intro t
  exact Runs.write_iff.trans ok

theorem Updates.commit (f : Store → Option Store) :
    Updates (ClassFlow.commit f ()) h (f h) := by
  intro t
  rw [ClassFlow.commit_iff]
  dsimp only
  cases f h with
  | none => constructor <;> intro bad <;> cases bad
  | some =>
    rw [Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq,and_iff_right rfl,Option.some.injEq]

theorem Updates.choose (input : Option A) {k : A → ProgramStep Unit} {op : A → Option Store}
    (ok : ∀ v, Updates (k v) h (op v)) :
    Updates (ClassFlow.choose input k) h (input >>= op) := by
  cases input with
  | none => exact blocked
  | some v => exact ok v

theorem Updates.require (cond : Prop) [Decidable cond] (ok : Updates code h out) :
    Updates (require cond code) h (do guard cond; out) := by
  by_cases good : cond
  · rw [AsyncElementsComposition.require,guard,ite_eq_left good,ite_eq_left good]
    exact ok
  · rw [AsyncElementsComposition.require,guard,ite_eq_right good,ite_eq_right good]
    exact blocked

theorem Updates.follow {first : ProgramStep Unit} {result : Option Store}
    {k : Unit → ProgramStep Unit} {op : Store → Option Store}
    (initial : Updates first h result) (next : ∀ s, Updates (k ()) s (op s)) :
    Updates (first.bind k) h (result >>= op) := by
  intro t
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,s,one,two⟩
    rw [initial.mp one]
    exact (next s).mp two
  · cases seen : result with
    | none => intro bad; cases bad
    | some s => exact fun ok => ⟨(),s,initial.mpr seen,(next s).mpr ok⟩

theorem At.forget {x : ProgramStep A} {op : Option (A × Store)} (ran : At x h op) :
    Updates (x.bind fun _ => .done ()) h (do let (_,u) ← op; return u) := by
  intro t
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨_,_,seen,done⟩
    cases done
    rw [ran.mp seen]
    rfl
  · cases seen : op with
    | none => intro bad; cases bad
    | some pair =>
      obtain ⟨v,s⟩ := pair
      intro eq
      cases eq
      exact ⟨_,_,ran.mpr seen,.done⟩

theorem Updates.choose_with (input : Option A) {k : A → ProgramStep Unit} {op : A → Option Store}
    (ok : ∀ v, input = some v → Updates (k v) h (op v)) :
    Updates (ClassFlow.choose input k) h (input >>= op) := by
  cases hit : input with
  | none => exact blocked
  | some v => exact ok v hit

theorem At.choose_with {B : Type} (input : Option A)
    {k : A → ProgramStep B} {op : A → Option (B × Store)}
    (ok : ∀ v, input = some v → At (k v) h (op v)) :
    At (ClassFlow.choose input k) h (input >>= op) := by
  cases hit : input with
  | none => exact blocked
  | some v => exact ok v hit

end JsProof.Test262.AsyncElementsComposition
