import FlowExecute

/-!
Proof rules for lexical scope, calls and abrupt completions. Use them
for open inputs without normalizing a whole AST or guessing a fuel bound.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow

variable {W Q R A B : Type} {m : System W Q R}
  {post : Post W A} {s t : W}

theorem wp.read {f : W → Plan W Q R A} :
    wp m (.read f) post s ↔ wp m (f s) post s := by
  constructor
  · rintro ⟨a,u,h,ok⟩
    exact ⟨a,u,Runs.read_iff.mp h,ok⟩
  · rintro ⟨a,u,h,ok⟩
    exact ⟨a,u,.read h,ok⟩

theorem wp.write {x : Plan W Q R A} :
    wp m (.write t x) post s ↔ wp m x post t := by
  constructor
  · rintro ⟨a,u,h,ok⟩
    exact ⟨a,u,Runs.write_iff.mp h,ok⟩
  · rintro ⟨a,u,h,ok⟩
    exact ⟨a,u,.write h,ok⟩

theorem wp.request {q : Q} {k : R → Plan W Q R A} :
    wp m (.request q k) post s ↔ m.permit q s ∧
    wp m (m.expand q) (fun r u => wp m (k r) post u) s := by
  constructor
  · rintro ⟨a,u,h,ok⟩
    obtain ⟨permit,r,v,first,second⟩ := Runs.request_iff.mp h
    exact ⟨permit,r,v,first,a,u,second,ok⟩
  · rintro ⟨permit,r,v,first,a,u,second,ok⟩
    exact ⟨a,u,.request permit first second,ok⟩

theorem wp.exact {x : Plan W Q R A} {a : A} (h : Runs m x s a t) :
    wp m x post s ↔ post a t :=
  ⟨fun w => w.result h.erase,fun ok => ⟨a,t,h,ok⟩⟩

theorem wp.erase {x : Plan W Q R A} (h : wp m x post s) : wp m.erase x post s := by
  obtain ⟨a,u,run,ok⟩ := h
  exact ⟨a,u,run.erase,ok⟩

/-- Once a total correctness judgment is proved, every completed run meets
the postcondition. All larger budgets eventually complete. -/
theorem wp.executable {x : Plan W Q R A} (h : wp m x post s) :
    (∃ n, ∀ k ≥ n, ∃ a u, run m.expand k x s = .done a u ∧ post a u) ∧
    ∀ n a u, run m.expand n x s = .done a u → post a u := by
  constructor
  · obtain ⟨a,u,r,ok⟩ := h
    obtain ⟨n,works⟩ := r.complete
    exact ⟨n,fun k enough => ⟨a,u,works k enough,ok⟩⟩
  · exact fun _ _ _ ran => h.result (run_sound ran)

section Actions
variable {sys : Machine} {state : World} {p : Action A} {k : A → Action B}
  {goal : Post World (Exit A)} {next : Post World (Exit B)}
  {frame : Frame} {receiver : Val}

theorem wp.thenDo :
    wp sys (Act.bind p k) next state ↔ wp sys p (fun r u =>
      match r with
      | .ok a => wp sys (k a) next u
      | .error err => next (.error err) u) state := by
  rw [Act.bind,wp.bind_iff]
  constructor
  · intro h
    apply h.consequence
    rintro (e|a) u done
    · change next (.error e) u
      exact wp.done.mp done
    · exact done
  · intro h
    apply h.consequence
    rintro (e|a) u done
    · change next (.error e) u at done
      exact wp.done.mpr done
    · exact done

theorem wp.enter :
    wp sys (Act.enter frame receiver p) goal state ↔
    wp sys p (fun r t => goal r {state with heap := t.heap})
      ⟨state.heap,[frame],receiver⟩ := by
  rw [Act.enter,wp.read,wp.write,wp.bind_iff]
  constructor
  · intro h
    apply h.consequence
    intro r t ok
    exact wp.done.mp (wp.write.mp (wp.read.mp ok))
  · intro h
    apply h.consequence
    intro r t ok
    exact wp.read.mpr (wp.write.mpr (wp.done.mpr ok))

theorem wp.scope :
    wp sys (Act.scope frame p) goal state ↔
    wp sys p (fun r t => ∃ localFrame outer,
      t.frames = localFrame :: outer ∧ goal r {t with frames := outer})
      {state with frames := frame :: state.frames} := by
  rw [Act.scope,wp.read,wp.write,wp.bind_iff]
  constructor
  · intro h
    apply h.consequence
    intro r t ok
    have pop := wp.read.mp ok
    cases eq : t.frames with
    | nil => rw [eq] at pop; exact False.elim (wp.blocked pop)
    | cons f fs =>
      rw [eq] at pop
      exact ⟨f,fs,rfl,wp.done.mp (wp.write.mp pop)⟩
  · intro h
    apply h.consequence
    rintro r t ⟨f,fs,eq,ok⟩
    apply wp.read.mpr
    rw [eq]
    exact wp.write.mpr (wp.done.mpr ok)

theorem Runs.restore {r : Exit A} {u : World}
    (h : Runs sys (Act.enter frame receiver p) state r u) :
    u.frames = state.frames ∧ u.receiver = state.receiver := by
  have done : wp sys (Act.enter frame receiver p)
      (fun _ t => t.frames = state.frames ∧ t.receiver = state.receiver) state := by
    obtain ⟨a,t,run,_⟩ := Runs.bind_iff.mp (Runs.write_iff.mp (Runs.read_iff.mp h))
    exact wp.enter.mpr ⟨a,t,run,rfl,rfl⟩
  exact done.result h.erase

/-- Replacing a component by another with the same relation preserves
all continuations and all post-stores, including abrupt exits. -/
theorem wp.replace {x y : Plan World Request Reply A} {cont : A → Plan World Request Reply B}
    {out : Post World B}
    (same : ∀ a t, Runs sys x state a t ↔ Runs sys y state a t) :
    wp sys (x.bind cont) out state ↔ wp sys (y.bind cont) out state := by
  rw [wp.bind_iff,wp.bind_iff]
  exact ⟨fun ⟨a,t,h,ok⟩ => ⟨a,t,(same a t).mp h,ok⟩,
    fun ⟨a,t,h,ok⟩ => ⟨a,t,(same a t).mpr h,ok⟩⟩

end Actions
end JsProof.Flow
