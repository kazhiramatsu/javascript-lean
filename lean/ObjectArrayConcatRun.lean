import ObjectArrayConcatPlan

/-! A source is probed only when all previous sources have been processed.
The work counter is the final reserved output position. A failed lookup
reserves nothing and a failed copy reserves its source's full width. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArrayConcat
open ArrayRange (Steps)

variable {S : Type}

def finish (ops : Ops S) (target : ObjectId) (h : Heap S) (n : Nat) :=
  (ops.range.edit.put h target Assign.lengthKey (ArrayCallback.indexValue n)).map
    (Outcome.map fun _ => Value.object target)

def visit (ops : Ops S) (target budget : Nat) (h : Heap S) (n : Nat) :
    List Value → Option (Outcome S Value)
  | [] => finish ops target h n
  | v :: vs =>
    (select ops h n v).bind fun decision =>
      Outcome.bind decision fun chunk t =>
        if n + chunk.width ≤ budget then
          (ArrayRange.perform ops.range t (chunk.jobs target n)).bind fun written =>
            Outcome.bind written fun _ u => visit ops target budget u (n+chunk.width) vs
        else none

inductive Visits (ops : Ops S) (target : ObjectId) :
    Heap S → Nat → List Value → Outcome S Value → Nat → Prop where
  | done : finish ops target h n = some out → Visits ops target h n [] out n
  | typeError : select ops h n v = some (.typeError,t) →
      Visits ops target h n (v :: vs) (.typeError,t) n
  | thrown : select ops h n v = some (.throwValue e,t) →
      Visits ops target h n (v :: vs) (.throwValue e,t) n
  | failed : select ops h n v = some (.normal chunk,t) →
      Steps ops.range t (chunk.jobs target n) (.typeError,u) →
      Visits ops target h n (v :: vs) (.typeError,u) (n+chunk.width)
  | raised : select ops h n v = some (.normal chunk,t) →
      Steps ops.range t (chunk.jobs target n) (.throwValue e,u) →
      Visits ops target h n (v :: vs) (.throwValue e,u) (n+chunk.width)
  | more : select ops h n v = some (.normal chunk,t) →
      Steps ops.range t (chunk.jobs target n) (.normal (),u) →
      Visits ops target u (n+chunk.width) vs out work →
      Visits ops target h n (v :: vs) out work

-- A success gives a chain of fully written chunks, followed by the
-- mandatory final Set of the length, even for a trailing sparse run.
inductive All (ops : Ops S) (target : Nat) :
    Heap S → Nat → List Value → Heap S → Nat → Prop where
  | nil : All ops target h n [] h n
  | cons : segment ops h v = some (.normal chunk,t) → n + chunk.width ≤ ArraySearch.limit →
      Steps ops.range t (chunk.jobs target n) (.normal (),u) →
      All ops target u (n+chunk.width) vs final last →
      All ops target h n (v :: vs) final last

variable {ops : Ops S} {h t : Heap S} {target n amount work budget : Nat}
  {vs : List Value} {out other : Outcome S Value}

theorem Visits.lower (ran : Visits ops target h n vs out work) : n ≤ work := by
  induction ran with
  | done | typeError | thrown => exact Nat.le_refl _
  | failed | raised => exact Nat.le_add_right _ _
  | more _ _ _ ih => exact Nat.le_trans (Nat.le_add_right _ _) ih

theorem Visits.upper (ran : Visits ops target h n vs out work)
    (start : n ≤ ArraySearch.limit) : work ≤ ArraySearch.limit := by
  induction ran with
  | done | typeError | thrown => exact start
  | failed read _ | raised read _ => exact (selected read).2
  | more read _ _ ih => exact ih (selected read).2

theorem Visits.complete (ran : Visits ops target h n vs out work) (enough : work ≤ budget) :
    visit ops target budget h n vs = some out := by
  induction ran with
  | done ok => exact ok
  | typeError bad | thrown bad => rw [visit,bad]; rfl
  | failed read writes | raised read writes =>
    rw [visit,read]
    dsimp only [Option.bind,Outcome.bind]
    rw [ite_eq_left enough,writes.result]
  | more read writes rest ih =>
    rw [visit,read]
    dsimp only [Option.bind,Outcome.bind]
    rw [ite_eq_left (Nat.le_trans rest.lower enough),writes.result]
    exact ih enough

theorem visit_iff (start : n ≤ budget) :
    visit ops target budget h n vs = some out ↔
      ∃ work, Visits ops target h n vs out work ∧ work ≤ budget := by
  refine ⟨?_,fun ⟨_,ran,enough⟩ => ran.complete enough⟩
  intro ok
  induction vs generalizing h n with
  | nil => exact ⟨_,.done ok,start⟩
  | cons v vs ih =>
    rw [visit] at ok
    obtain ⟨⟨decision,t⟩,read,tail⟩ := Assign.bind_some_iff.mp ok
    cases decision with
    | typeError => cases tail; exact ⟨_,.typeError read,start⟩
    | throwValue => cases tail; exact ⟨_,.thrown read,start⟩
    | normal chunk =>
      dsimp only [Outcome.bind] at tail
      split at tail
      · next fits =>
        obtain ⟨⟨written,u⟩,acted,done⟩ := Assign.bind_some_iff.mp tail
        have steps := ArrayRange.perform_iff.mp acted
        cases written with
        | typeError => cases done; exact ⟨_,.failed read steps,fits⟩
        | throwValue => cases done; exact ⟨_,.raised read steps,fits⟩
        | normal token =>
          cases token
          obtain ⟨w,rest,room⟩ := ih fits done
          exact ⟨w,.more read steps rest,room⟩
      · cases tail

theorem Visits.deterministic (left : Visits ops target h n vs out work)
    (right : Visits ops target h n vs other amount) : out = other :=
  Option.some.inj ((left.complete (Nat.le_add_right _ amount)).symm.trans
    (right.complete (Nat.le_add_left _ work)))

theorem Visits.success {v : Value} (ran : Visits ops target h n vs (.normal v,t) work) :
    v = .object target ∧ ∃ before, All ops target h n vs before work ∧
      ops.range.edit.put before target Assign.lengthKey (ArrayCallback.indexValue work) =
        some (.normal (),t) := by
  generalize eq : (Completion.normal v,t) = observed at ran
  induction ran with
  | done ok =>
    obtain ⟨⟨answer,u⟩,last,done⟩ := Assign.map_some ok
    cases answer with
    | normal token => cases token; cases done; cases eq; exact ⟨rfl,_,.nil,last⟩
    | _ => cases done; cases eq
  | more read steps _ ih =>
    obtain ⟨returned,before,all,last⟩ := ih eq
    exact ⟨returned,before,.cons (selected read).1 (selected read).2 steps all,last⟩
  | _ => cases eq

end JsProof.Objects.ArrayConcat
