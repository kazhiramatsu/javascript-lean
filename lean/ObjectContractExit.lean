import ObjectContract

/-!
ECMA-262 (2025) §14.15.3. As in the two success/throw continuations
of JSCert run_stat_try, cleanup sees the last state on either path.
Normal values are already filled. This fragment has no empty, break,
continue or return completions. A client supplies catch binding and
any allocation required by the abstract TypeError marker.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.Logic

variable {W A B C : Type} {x : Action W A} {k : Completion A → Action W B}
  {p i : W → Prop} {q : Post W A} {r : Post W B} {s t : W} {c : Completion A}

/-- Observe both normal and abrupt exits. Absence is not an exit. -/
def resume (x : Action W A) (k : Completion A → Action W B) : Action W B := fun s =>
  match x s with
  | some (c,t) => k c t
  | none => none

theorem resume_at (h : x s = some (c,t)) : resume x k s = k c t := by rw [resume,h]

theorem wp.resume_iff :
    wp (resume x k) r s ↔ wp x (fun a u => wp (k a) r u) s := by
  cases h : x s with
  | none =>
    have empty : resume x k s = none := by rw [resume,h]
    exact ⟨fun a => False.elim (wp.unsupported empty a),
      fun a => False.elim (wp.unsupported h a)⟩
  | some out =>
    obtain ⟨a,u⟩ := out
    rw [wp.of_result h]
    unfold wp
    rw [resume_at h]

theorem Triple.resume (step : Triple p x q) (rest : ∀ a, Triple (q a) (k a) r) :
    Triple p (Logic.resume x k) r :=
  fun u pre => wp.resume_iff.mpr (step.consequence (fun _ h => h) rest u pre)

theorem Preserves.resume (body : Preserves x i) (rest : ∀ a, Preserves (k a) i) :
    Preserves (Logic.resume x k) i := by
  intro u b v inv eq
  cases h : x u with
  | none => rw [Logic.resume,h] at eq; cases eq
  | some out =>
    obtain ⟨a,t⟩ := out
    rw [resume_at h] at eq
    exact rest a t b v (body u a t inv h) eq

def handle (x onType : Action W A) (onValue : Value → Action W A) : Action W A :=
  resume x fun c => match c with
    | .normal v => pure v
    | .typeError => onType
    | .throwValue e => onValue e

theorem Triple.handle {onType : Action W A} {onValue : Value → Action W A} {post : Post W A}
    (body : Triple p x q) (normal : ∀ a u, q (.normal a) u → post (.normal a) u)
    (failed : Triple (q .typeError) onType post)
    (thrown : ∀ e, Triple (q (.throwValue e)) (onValue e) post) :
    Triple p (Logic.handle x onType onValue) post := by
  apply body.resume
  intro a
  cases a with
  | normal v => exact fun u pre => ⟨_,u,rfl,normal v u pre⟩
  | typeError => exact failed
  | throwValue e => exact thrown e

def overrideWith (saved : Completion A) : Completion B → Completion A
  | .normal _ => saved
  | .typeError => .typeError
  | .throwValue e => .throwValue e

def cleanup (x : Action W A) (after : Action W B) : Action W A :=
  resume x fun saved => resume after fun final u => some (overrideWith saved final,u)

variable {after : Action W B} {last : Action W C} {u : W} {b : Completion B}

theorem cleanup_result (body : x s = some (c,t)) (finish : after t = some (b,u)) :
    cleanup x after s = some (overrideWith c b,u) := by
  rw [cleanup,resume_at body,resume_at finish]

theorem cleanup_unsupported (body : x s = none) : cleanup x after s = none := by
  rw [cleanup,resume,body]

theorem cleanup_missing (body : x s = some (c,t)) (missing : after t = none) :
    cleanup x after s = none := by rw [cleanup,resume_at body,resume,missing]

theorem wp.cleanup_iff : wp (cleanup x after) q s ↔
    wp x (fun a v => wp after (fun f z => q (overrideWith a f) z) v) s := by
  cases h : x s with
  | none =>
    have empty : cleanup x after s = none := by rw [cleanup,resume,h]
    exact ⟨fun a => False.elim (wp.unsupported empty a),
      fun a => False.elim (wp.unsupported h a)⟩
  | some out =>
    obtain ⟨a,v⟩ := out
    rw [wp.of_result h]
    cases z : after v with
    | none =>
      exact ⟨fun a => False.elim (wp.unsupported (cleanup_missing h z) a),
        fun a => False.elim (wp.unsupported z a)⟩
    | some endState =>
      obtain ⟨f,w⟩ := endState
      rw [wp.of_result (cleanup_result h z),wp.of_result z]

theorem Triple.cleanup {post : Post W A} (body : Triple p x q)
    (finish : ∀ a, Triple (q a) after (fun f z => post (overrideWith a f) z)) :
    Triple p (Logic.cleanup x after) post :=
  fun s pre => wp.cleanup_iff.mpr (body.consequence (fun _ h => h) finish s pre)

theorem Preserves.cleanup (body : Preserves x i) (finish : Preserves after i) :
    Preserves (Logic.cleanup x after) i := by
  apply body.resume
  intro a
  apply finish.resume
  intro f u z v inv result
  cases result
  exact inv

/-- Two nested finalizers run inside out. The last abrupt completion wins. -/
theorem cleanup_assoc :
    cleanup (cleanup x after) last s = cleanup x (cleanup after last) s := by
  cases h : x s with
  | none => rw [cleanup_unsupported (cleanup_unsupported h),cleanup_unsupported h]
  | some out =>
    obtain ⟨a,t⟩ := out
    cases g : after t with
    | none =>
      rw [cleanup_unsupported (cleanup_missing h g),cleanup_missing h (cleanup_unsupported g)]
    | some mid =>
      obtain ⟨b,v⟩ := mid
      cases z : last v with
      | none => rw [cleanup_missing (cleanup_result h g) z,cleanup_missing h (cleanup_missing g z)]
      | some final =>
        obtain ⟨f,w⟩ := final
        rw [cleanup_result (cleanup_result h g) z,cleanup_result h (cleanup_result g z)]
        cases f <;> rfl

end JsProof.Objects.Logic
