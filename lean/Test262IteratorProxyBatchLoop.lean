import Test262IteratorProxyBatchRun

/-! Carry the heap through the entire for-of loop, including every
earlier log and helper frame. Fuel is charged per method entry. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProxyBatch
open Objects
open IteratorTrace (Memory)

abbrev State := ObjectId × List Pair × Memory

def step (p : Program) : State → Option State
  | (cls,[],h) => some (cls,[],h)
  | (cls,q :: ps,h) => do
    let t ← trial p cls q h
    return (cls,ps,t)

def loop (p : Program) : Nat → State → Bool
  | 0,s => s.2.1.isEmpty
  | n+1,s => match step p s with
    | none => false
    | some u => loop p n u

inductive Runs (p : Program) (cls : ObjectId) : List Pair → Memory → Memory → Prop where
  | done : Runs p cls [] h h
  | more : Trial p cls q h t → Runs p cls ps t u → Runs p cls (q::ps) h u

theorem runs {p n s} (ok : loop p n s = true) :
    ∃ u, Runs p s.1 s.2.1 s.2.2 u := by
  induction n generalizing s with
  | zero =>
    obtain ⟨cls,ps,h⟩ := s
    cases ps with
    | nil => exact ⟨h,.done⟩
    | cons => cases ok
  | succ n ih =>
    obtain ⟨cls,ps,h⟩ := s
    cases ps with
    | nil => exact ⟨h,.done⟩
    | cons q qs =>
      rw [loop,step] at ok
      cases ran : trial p cls q h with
      | none => rw [ran] at ok; cases ok
      | some t =>
        rw [ran] at ok
        obtain ⟨u,tail⟩ := ih (s := (cls,qs,t)) ok
        exact ⟨u,.more (trial_ok ran) tail⟩

def check (p : Program) := match prepare p with
  | none => false
  | some s => loop p 5 s

def Verified (p : Program) :=
  ∃ cls ps h u, Prepared p cls ps h ∧ Runs p cls ps h u

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  split at ok
  · cases ok
  next s setupDone =>
    obtain ⟨u,run⟩ := runs ok
    exact ⟨_,_,_,u,prepared setupDone,run⟩

end JsProof.Test262.IteratorProxyBatch
