import FlowLinear

/-!
A test command either returns a Boolean with a new store or blocks.
A failed assertion keeps the first failing store and bypasses the tail.
The distinction between failure and blocking survives concatenation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.Linear.Trials

variable {W T : Type} (step : T → Code W Bool)

def run : List T → Code W Bool
  | [] => .done true
  | test :: xs => (step test).bind fun ok => if ok then run xs else .done false

def Trace (xs : List T) (s : W) (b : Bool) (t : W) :=
  VM.Trace expansion (VM.start (run step xs) s) (VM.start (.done b) t)

theorem trace_iff {xs : List T} {s t : W} {b : Bool} :
    Trace step xs s b t ↔ effect (run step xs) s = some (b,t) :=
  Linear.trace_iff

theorem append_eq (xs ys : List T) (s : W) :
    effect (run step (xs ++ ys)) s = (effect (run step xs) s >>= fun result =>
      if result.1 then effect (run step ys) result.2 else some (false,result.2)) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,run,sequence]
    conv => rhs; arg 1; rw [run,sequence]
    cases effect (step x) s with
    | none => rfl
    | some p =>
      obtain ⟨b,t⟩ := p
      cases b with
      | false => rfl
      | true => exact ih t

variable {step} {xs ys : List T} {s t : W}

theorem append_iff : Trace step (xs ++ ys) s true t ↔
    ∃ u, Trace step xs s true u ∧ Trace step ys u true t := by
  rw [trace_iff,append_eq]
  constructor
  · intro ok
    cases r : effect (run step xs) s with
    | none => rw [r] at ok; cases ok
    | some pair =>
      obtain ⟨b,u⟩ := pair
      rw [r] at ok
      cases b with
      | false => cases ok
      | true => exact ⟨u,(trace_iff step).mpr r,(trace_iff step).mpr ok⟩
  · rintro ⟨u,head,tail⟩
    rw [(trace_iff step).mp head]
    exact (trace_iff step).mp tail

theorem refused (failed : Trace step xs s false t) (ys : List T) :
    Trace step (xs ++ ys) s false t := by
  rw [trace_iff,append_eq,(trace_iff step).mp failed]
  rfl

theorem blocked (bad : effect (run step xs) s = none) (ys : List T) :
    effect (run step (xs ++ ys)) s = none := by rw [append_eq,bad]; rfl

theorem first_failure (failed : Trace step xs s false t) :
    ∃ before x after u, xs = before ++ x :: after ∧ Trace step before s true u ∧
      VM.Trace expansion (VM.start (step x) u) (VM.start (.done false) t) := by
  induction xs generalizing s with
  | nil =>
    rw [trace_iff] at failed
    cases failed
  | cons x xs ih =>
    rw [trace_iff,run,sequence] at failed
    cases p : effect (step x) s with
    | none => rw [p] at failed; cases failed
    | some pair =>
      obtain ⟨b,u⟩ := pair
      rw [p] at failed
      cases b with
      | false =>
        change some (false,u) = some (false,t) at failed
        cases failed
        exact ⟨[],x,xs,s,rfl,.refl,Linear.trace_iff.mpr p⟩
      | true =>
        obtain ⟨before,y,after,v,eq,seen,stop⟩ := ih ((trace_iff step).mpr failed)
        refine ⟨x::before,y,after,v,?_,?_,stop⟩
        · rw [eq]; rfl
        · rw [trace_iff,run,sequence,p]
          exact (trace_iff step).mp seen

end JsProof.Flow.Linear.Trials
