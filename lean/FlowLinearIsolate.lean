import FlowLinear

/-!
Invoke a stateful subprogram with private storage. Private writes change
the state threaded through the continuation, leaving the outer store alone.
The caller receives both the result and the complete private store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.Linear

variable {S W A : Type}

def isolate (s : S) : Code S A → Code W (A × S)
  | .done a => .done (a,s)
  | .blocked reason => .blocked reason
  | .read k => .read fun _ => isolate s (k s)
  | .write t next => isolate t next
  | .request q _ => nomatch q

theorem isolate_eq (s : S) (x : Code S A) (w : W) :
    effect (isolate s x) w = (effect x s).map (fun p => (p,w)) := by
  induction x generalizing s with
  | done | blocked => rfl
  | read k ih => exact ih s s
  | write t next ih => exact ih t
  | request q _ => exact nomatch q

variable {s t : S} {w z : W} {x : Code S A} {a : A}

theorem isolate_iff :
    Runs machine (isolate s x) w (a,t) z ↔ Runs machine x s a t ∧ w = z := by
  rw [runs_iff,runs_iff,isolate_eq]
  constructor
  · cases h : effect x s with
    | none => exact fun h => nomatch h
    | some result => intro ok; cases ok; exact ⟨rfl,rfl⟩
  · rintro ⟨h,rfl⟩
    rw [h]
    rfl

theorem isolate_trace :
    VM.Trace expansion (VM.start (isolate s x) w) (VM.start (.done (a,t)) z) ↔
    VM.Trace expansion (VM.start x s) (VM.start (.done a) t) ∧ w = z := by
  rw [VM.execution_iff,VM.execution_iff]
  exact isolate_iff

theorem saved_eq {x : Code S Unit} {result : Option S} (s : S)
    (law : ∀ t, Runs machine x s () t ↔ result = some t) :
    effect x s = result.map (Prod.mk ()) := by
  cases h : result with
  | some t => exact runs_iff.mp ((law t).mpr h)
  | none =>
    rcases eq : effect x s with _|⟨⟨⟩,t⟩
    · rfl
    · cases h.symm.trans ((law t).mp (runs_iff.mpr eq))

end JsProof.Flow.Linear
