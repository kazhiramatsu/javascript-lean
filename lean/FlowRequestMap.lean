import FlowVisit
import FlowMachine

/-! Relabel the request boundary of a plan. The two handlers may have
different implementations. Equality of their permitted results and
post-states suffices for every surrounding continuation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.RequestMap

variable {W Q I R A : Type}

def route (f : Q → I) : Plan W Q R A → Plan W I R A
  | .done a => .done a
  | .blocked why => .blocked why
  | .read k => .read fun s => route f (k s)
  | .write s x => .write s (route f x)
  | .request q k => .request (f q) fun r => route f (k r)

def Matches (f : Q → I) (small : System W Q R) (big : System W I R) :=
  ∀ q s r t, Runs big (.send (f q)) s r t ↔ Runs small (.send q) s r t

variable {f : Q → I} {small : System W Q R} {big : System W I R}
  {x : Plan W Q R A} {s t : W} {a : A}

theorem runs_iff (same : Matches f small big) :
    Runs big (route f x) s a t ↔ Runs small x s a t := by
  induction x generalizing s with
  | done => rw [route,Runs.done_iff,Runs.done_iff]
  | blocked =>
    rw [route]
    constructor <;> intro no <;> cases no
  | read k ih => rw [route,Runs.read_iff,Runs.read_iff]; exact ih _
  | write u x ih => rw [route,Runs.write_iff,Runs.write_iff]; exact ih
  | request q k ih =>
    rw [route]
    constructor
    · intro run
      obtain ⟨allowed,r,u,body,more⟩ := Runs.request_iff.mp run
      have hit := (same q s r u).mp (Runs.send_iff.mpr ⟨allowed,body⟩)
      exact .request (Runs.send_iff.mp hit).1 (Runs.send_iff.mp hit).2 ((ih r).mp more)
    · intro run
      obtain ⟨allowed,r,u,body,more⟩ := Runs.request_iff.mp run
      have hit := (same q s r u).mpr (Runs.send_iff.mpr ⟨allowed,body⟩)
      exact .request (Runs.send_iff.mp hit).1 (Runs.send_iff.mp hit).2 ((ih r).mpr more)

variable {e : Expansion W Q R} {d : Expansion W I R}

theorem trace_iff (same : Matches f (plain e) (plain d)) :
    VM.Trace d (VM.start (route f x) s) (VM.start (.done a) t) ↔
    VM.Trace e (VM.start x s) (VM.start (.done a) t) := by
  rw [VM.execution_iff,VM.execution_iff]; exact runs_iff same

/-- For handlers without nested requests, even an unfinished plan
has the same reachable requests, including their exact entry states.
No injectivity of the relabeling function is required. -/
theorem visits_iff (same : Matches f (plain e) (plain d))
    (smallLeaf : ∀ q s q' u, Visits e (e q) s q' u → False)
    (bigLeaf : ∀ q s i u, Visits d (d (f q)) s i u → False) {i : I} :
    Visits d (route f x) s i t ↔ ∃ q, f q = i ∧ Visits e x s q t := by
  induction x generalizing s with
  | done | blocked =>
    rw [route]
    constructor
    · intro no; cases no
    · rintro ⟨_,_,no⟩; cases no
  | read k ih =>
    rw [route]
    constructor
    · intro visit
      cases visit with
      | read sub =>
        obtain ⟨q,h,v⟩ := (ih _).mp sub
        exact ⟨q,h,.read v⟩
    · rintro ⟨q,h,v⟩
      cases v with
      | read sub => exact .read ((ih _).mpr ⟨q,h,sub⟩)
  | write u x ih =>
    rw [route]
    constructor
    · intro visit
      cases visit with
      | write sub =>
        obtain ⟨q,h,v⟩ := ih.mp sub
        exact ⟨q,h,.write v⟩
    · rintro ⟨q,h,v⟩
      cases v with
      | write sub => exact .write (ih.mpr ⟨q,h,sub⟩)
  | request q k ih =>
    rw [route]
    constructor
    · intro visit
      cases visit with
      | here => exact ⟨q,rfl,.here⟩
      | inside sub => exact False.elim (bigLeaf _ _ _ _ sub)
      | after run sub =>
        obtain ⟨op,h,v⟩ := (ih _).mp sub
        have body := (same q _ _ _).mp (Runs.send_iff.mpr ⟨trivial,run⟩)
        exact ⟨op,h,.after (Runs.send_iff.mp body).2 v⟩
    · rintro ⟨op,h,v⟩
      cases v with
      | here => cases h; exact .here
      | inside sub => exact False.elim (smallLeaf _ _ _ _ sub)
      | after run sub =>
        have body := (same q _ _ _).mpr (Runs.send_iff.mpr ⟨trivial,run⟩)
        exact .after (Runs.send_iff.mp body).2 ((ih _).mpr ⟨op,h,sub⟩)

end JsProof.Flow.RequestMap
