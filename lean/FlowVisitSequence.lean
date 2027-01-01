import FlowVisit

/-!
A request reached by a composition belongs to the first plan or to
the continuation at the actual result and state of the first plan.
A visit in a partial computation does not require eventual success.
-/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Flow.Visits

variable {W Q R A B : Type} {e : Expansion W Q R} {x : Plan W Q R A}
  {k : A → Plan W Q R B} {s u : W} {q : Q}

theorem bind_iff : Visits e (x.bind k) s q u ↔
    Visits e x s q u ∨ ∃ a t, Runs (plain e) x s a t ∧ Visits e (k a) t q u := by
  induction x generalizing s with
  | done a =>
    constructor
    · exact fun h => .inr ⟨a,s,.done,h⟩
    · rintro (h|⟨_,_,run,visit⟩)
      · cases h
      · cases run
        exact visit
  | blocked =>
    constructor
    · intro h; cases h
    · rintro (h|⟨_,_,h,_⟩) <;> cases h
  | read f ih =>
    constructor
    · intro h
      cases h with
      | read visit =>
        rcases (ih s).mp visit with before|⟨a,t,run,after⟩
        · exact .inl (.read before)
        · exact .inr ⟨a,t,.read run,after⟩
    · rintro (h|⟨a,t,run,after⟩)
      · cases h with
        | read visit => exact .read ((ih s).mpr (.inl visit))
      · exact .read ((ih s).mpr (.inr ⟨a,t,Runs.read_iff.mp run,after⟩))
  | write t y ih =>
    constructor
    · intro h
      cases h with
      | write visit =>
        rcases ih.mp visit with before|⟨a,z,run,after⟩
        · exact .inl (.write before)
        · exact .inr ⟨a,z,.write run,after⟩
    · rintro (h|⟨a,z,run,after⟩)
      · cases h with
        | write visit => exact .write (ih.mpr (.inl visit))
      · exact .write (ih.mpr (.inr ⟨a,z,Runs.write_iff.mp run,after⟩))
  | request call resume ih =>
    constructor
    · intro h
      cases h with
      | here => exact .inl .here
      | inside sub => exact .inl (.inside sub)
      | after body visit =>
        rcases (ih _).mp visit with earlier|⟨a,t,run,later⟩
        · exact .inl (.after body earlier)
        · exact .inr ⟨a,t,.request trivial body run,later⟩
    · rintro (h|⟨a,t,run,visit⟩)
      · cases h with
        | here => exact .here
        | inside sub => exact .inside sub
        | after body earlier => exact .after body ((ih _).mpr (.inl earlier))
      · obtain ⟨_,r,v,body,tail⟩ := Runs.request_iff.mp run
        exact .after body ((ih r).mpr (.inr ⟨a,t,tail,visit⟩))

theorem bind_left (h : Visits e x s q u) : Visits e (x.bind k) s q u :=
  bind_iff.mpr (.inl h)

theorem bind_right {a : A} {t : W} (run : Runs (plain e) x s a t)
    (h : Visits e (k a) t q u) : Visits e (x.bind k) s q u :=
  bind_iff.mpr (.inr ⟨a,t,run,h⟩)

end JsProof.Flow.Visits
