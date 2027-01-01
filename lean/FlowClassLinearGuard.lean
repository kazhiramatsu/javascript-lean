import FlowClassSeries

/-! Use a successful guard or optional observation as a logical
    premise. The guard itself cannot change the current state. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Linear
open Commands (receipt)

variable {A B W : Type} {h t : W} {p : Code W A} {out : A}

theorem insisting {ok : Bool} :
    Runs machine (insist ok p) h out t ↔ ok = true ∧ Runs machine p h out t := by
  cases ok with
  | true => exact ⟨(fun x => ⟨rfl,x⟩),And.right⟩
  | false => exact ⟨(fun x => by cases x),fun ⟨x,_⟩ => nomatch x⟩

theorem fetching {o : Option B} {k : B → Code W A} :
    Runs machine (fetch o k) h out t ↔ ∃ b, o = some b ∧ Runs machine (k b) h out t := by
  cases o with
  | none => exact ⟨(fun x => by cases x),fun ⟨_,x,_⟩ => nomatch x⟩
  | some b =>
    constructor
    · exact fun x => ⟨b,rfl,x⟩
    · rintro ⟨_,eq,x⟩; cases eq; exact x

theorem returning {f : Option A} (same : effect p h = f.map fun a => (a,h)) :
    Runs machine p h out t ↔ f = some out ∧ h = t := by
  rw [runs_iff,same]
  cases f with
  | none => exact ⟨(fun x => nomatch x),fun ⟨x,_⟩ => nomatch x⟩
  | some a =>
    constructor
    · intro x; cases x; exact ⟨rfl,rfl⟩
    · rintro ⟨x,rfl⟩; cases x; rfl

theorem to_effect {op : Code W Unit} {result : Option W}
    (ok : ∀ t, Runs machine op h () t ↔ result = some t) :
    effect op h = result.map receipt := by
  cases run : effect op h with
  | none =>
    cases last : result with
    | none => rfl
    | some t =>
      have ran := runs_iff.mp ((ok t).mpr last)
      rw [run] at ran
      cases ran
  | some pair =>
    rcases pair with ⟨⟨⟩,t⟩
    rw [(ok t).mp (runs_iff.mpr run)]
    rfl

end JsProof.Flow.Linear
