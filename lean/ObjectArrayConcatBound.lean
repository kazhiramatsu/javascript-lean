import ObjectArrayConcatStop

/-! Streaming variant for very large array-like arguments. Bound only
the prefix actually probed. A thrown completion on that prefix proves
the same result for the complete source, without constructing billions
of list cells. A successful partial read never proves a normal result. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArrayConcat

private theorem range_prefix {a b : Nat} (le : a ≤ b) :
    ∃ tail, List.range b = List.range a ++ tail := by
  induction le with
  | refl => exact ⟨[],(List.append_nil _).symm⟩
  | step _ ih =>
    obtain ⟨more,eq⟩ := ih
    rw [List.range_succ,eq,List.append_assoc]
    exact ⟨_,rfl⟩

def Chunk.view (target n budget : Nat) : Chunk → List ArrayRange.Action
  | .item v => if n + 1 ≤ budget then [.create target n v] else []
  | .spread i len =>
    (List.range (min len (budget-n))).map fun k => .edit (.copy i target k (n+k))

theorem Chunk.view_prefix (chunk : Chunk) (target n budget : Nat) :
    ∃ tail, chunk.jobs target n = chunk.view target n budget ++ tail := by
  cases chunk with
  | item v =>
    by_cases room : n+1 ≤ budget
    · exact ⟨[],by rw [Chunk.view,ite_eq_left room]; rfl⟩
    · exact ⟨[.create target n v],by rw [Chunk.view,ite_eq_right room]; rfl⟩
  | spread i len =>
    obtain ⟨tail,parts⟩ := range_prefix (Nat.min_le_left len (budget-n))
    rw [Chunk.jobs,Chunk.view,parts,List.map_append]
    exact ⟨_,rfl⟩

theorem Chunk.full {chunk : Chunk} {target n budget : Nat} (room : n+chunk.width ≤ budget) :
    chunk.view target n budget = chunk.jobs target n := by
  cases chunk with
  | item => exact ite_eq_left room
  | spread i len =>
    have le : len ≤ budget-n := Nat.le_sub_of_add_le (Nat.add_comm n len ▸ room)
    rw [Chunk.view,Nat.min_eq_left le]
    rfl

variable {S : Type}

def stream (ops : Ops S) (target budget : Nat) (h : Heap S) (n : Nat) :
    List Value → Option (Outcome S Value)
  | [] => finish ops target h n
  | v :: vs =>
    (select ops h n v).bind fun decision =>
      Outcome.bind decision fun chunk t =>
        (ArrayRange.perform ops.range t (chunk.view target n budget)).bind fun written =>
          Outcome.bind written fun _ u =>
            if n+chunk.width ≤ budget then stream ops target budget u (n+chunk.width) vs
            else none

inductive Within (ops : Ops S) (target budget : Nat) :
    Heap S → Nat → List Value → Outcome S Value → Prop where
  | done : finish ops target h n = some out → Within ops target budget h n [] out
  | typeError : select ops h n v = some (.typeError,t) →
      Within ops target budget h n (v :: vs) (.typeError,t)
  | thrown : select ops h n v = some (.throwValue e,t) →
      Within ops target budget h n (v :: vs) (.throwValue e,t)
  | failed : select ops h n v = some (.normal chunk,t) →
      ArrayRange.Steps ops.range t (chunk.view target n budget) (.typeError,u) →
      Within ops target budget h n (v :: vs) (.typeError,u)
  | raised : select ops h n v = some (.normal chunk,t) →
      ArrayRange.Steps ops.range t (chunk.view target n budget) (.throwValue e,u) →
      Within ops target budget h n (v :: vs) (.throwValue e,u)
  | more : select ops h n v = some (.normal chunk,t) → n + chunk.width ≤ budget →
      ArrayRange.Steps ops.range t (chunk.jobs target n) (.normal (),u) →
      Within ops target budget u (n+chunk.width) vs out →
      Within ops target budget h n (v :: vs) out

variable {ops : Ops S} {h t : Heap S} {target n budget work : Nat}
  {vs : List Value} {out : Outcome S Value} {v : Value}

theorem Within.complete (ran : Within ops target budget h n vs out) :
    stream ops target budget h n vs = some out := by
  induction ran with
  | done last => exact last
  | typeError bad | thrown bad => rw [stream,bad]; rfl
  | failed read writes | raised read writes =>
    rw [stream,read]
    dsimp only [Option.bind,Outcome.bind]
    rw [writes.result]
  | more read room steps _ ih =>
    rw [stream,read]
    dsimp only [Option.bind,Outcome.bind]
    rw [Chunk.full room,steps.result]
    exact (ite_eq_left room).trans ih

theorem stream_iff :
    stream ops target budget h n vs = some out ↔ Within ops target budget h n vs out := by
  refine ⟨?_,Within.complete⟩
  intro ok
  induction vs generalizing h n with
  | nil => exact .done ok
  | cons v vs ih =>
    rw [stream] at ok
    obtain ⟨⟨decision,t⟩,read,tail⟩ := Assign.bind_some_iff.mp ok
    cases decision with
    | typeError => cases tail; exact .typeError read
    | throwValue => cases tail; exact .thrown read
    | normal chunk =>
      obtain ⟨⟨reply,u⟩,acted,rest⟩ := Assign.bind_some_iff.mp tail
      have steps := ArrayRange.perform_iff.mp acted
      cases reply with
      | typeError => cases rest; exact .failed read steps
      | throwValue => cases rest; exact .raised read steps
      | normal token =>
        cases token
        dsimp only [Outcome.bind] at rest
        split at rest
        · next room =>
          rw [Chunk.full room] at steps
          exact .more read room steps (ih rest)
        · cases rest

private theorem extend {chunk : Chunk} {result : Outcome S Unit}
    (seen : ArrayRange.Steps ops.range h (chunk.view target n budget) result)
    (bad : result.1 ≠ .normal ()) :
    ArrayRange.Steps ops.range h (chunk.jobs target n) result := by
  obtain ⟨tail,eq⟩ := chunk.view_prefix target n budget
  rw [eq]
  exact seen.stops_after bad

theorem Within.runs (ran : Within ops target budget h n vs out) :
    ∃ cost, Visits ops target h n vs out cost := by
  induction ran with
  | done last => exact ⟨_,.done last⟩
  | typeError failed => exact ⟨_,.typeError failed⟩
  | thrown failed => exact ⟨_,.thrown failed⟩
  | failed read writes => exact ⟨_,.failed read (extend writes (by intro no; cases no))⟩
  | raised read writes => exact ⟨_,.raised read (extend writes (by intro no; cases no))⟩
  | more read _ writes _ ih =>
    obtain ⟨cost,next⟩ := ih
    exact ⟨cost,.more read writes next⟩

theorem Visits.within (ran : Visits ops target h n vs out work) (room : work ≤ budget) :
    Within ops target budget h n vs out := by
  induction ran with
  | done last => exact .done last
  | typeError failed => exact .typeError failed
  | thrown failed => exact .thrown failed
  | failed read writes => exact .failed read (by rw [Chunk.full room]; exact writes)
  | raised read writes => exact .raised read (by rw [Chunk.full room]; exact writes)
  | more read writes rest ih => exact .more read (Nat.le_trans rest.lower room) writes (ih room)

theorem Within.normal_bound (ran : Within ops target budget h n vs (.normal v,t))
    (start : n ≤ budget) : ∃ work, Visits ops target h n vs (.normal v,t) work ∧ work ≤ budget := by
  generalize eq : (Completion.normal v,t) = observed at ran
  induction ran with
  | done last => cases eq; exact ⟨_,.done last,start⟩
  | more read room writes _ ih =>
    obtain ⟨cost,next,enough⟩ := ih room eq
    exact ⟨cost,.more read writes next,enough⟩
  | _ => cases eq

end JsProof.Objects.ArrayConcat
