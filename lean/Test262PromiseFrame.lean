import Test262Reaction
import Test262AsyncPromise

/-!
ECMA-262 §27.2.1. The postcondition records the exact jobs *added* by a
synchronous segment, without counting pre-existing work or dequeued jobs.
Outstanding subscribers of an allocated promise are either still registered
in order or represented by a contiguous block in the job sequence. Once
settled, the outcome (including object identity) survives later operations.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Async
open Reactions
variable {α : Type} {s t u : State α} {xs ys : List (Job α)}

structure Change (s t : State α) (added : List (Job α)) : Prop where
  fresh : s.fresh ≤ t.fresh
  retain : ∀ {id r}, id < s.fresh → s.lookup id = some (.settled r) →
    t.lookup id = some (.settled r)
  waiting : ∀ {id ks}, id < s.fresh → s.lookup id = some (.pending ks) →
    (∃ more, t.lookup id = some (.pending (ks ++ more))) ∨
    ∃ r left right, r.supported = true ∧ t.lookup id = some (.settled r) ∧
      added = left ++ jobs ks r ++ right

def Local (s t : State α) : Prop :=
  ∃ added, t.queue = s.queue ++ added ∧ Change s t added

theorem Change.unchanged {s t : State α} {added : List (Job α)}
    (fresh : s.fresh ≤ t.fresh)
    (same : ∀ id, id < s.fresh → t.lookup id = s.lookup id) : Change s t added := by
  refine ⟨fresh,fun {id _} lt was => (same id lt).trans was,?_⟩
  intro id ks lt was
  exact .inl ⟨[],by rw [List.append_nil,same id lt,was]⟩

theorem Change.refl (s : State α) : Change s s [] :=
  unchanged (Nat.le_refl _) (fun _ _ => rfl)

theorem jobs_append (a b : List α) (r : Outcome) :
    jobs (a ++ b) r = jobs a r ++ jobs b r := List.map_append

theorem Change.trans (ab : Change s t xs) (bc : Change t u ys) :
    Change s u (xs ++ ys) := by
  refine ⟨Nat.le_trans ab.fresh bc.fresh,?_,?_⟩
  · intro id r lt was
    exact bc.retain (Nat.lt_of_lt_of_le lt ab.fresh) (ab.retain lt was)
  · intro id ks lt was
    have valid := Nat.lt_of_lt_of_le lt ab.fresh
    rcases ab.waiting lt was with ⟨more,remains⟩ | ⟨r,l,f,ok,settled,order⟩
    · rcases bc.waiting valid remains with ⟨last,h⟩ | ⟨r,l,f,ok,settled,order⟩
      · exact .inl ⟨more ++ last,by rw [← List.append_assoc]; exact h⟩
      · refine .inr ⟨r,xs ++ l,jobs more r ++ f,ok,settled,?_⟩
        rw [order,jobs_append]
        simp only [List.append_assoc]
    · refine .inr ⟨r,l,f ++ ys,ok,bc.retain valid settled,?_⟩
      rw [order,List.append_assoc]

theorem Local.refl (s : State α) : Local s s :=
  ⟨[],(List.append_nil _).symm,Change.refl s⟩

theorem Local.trans (ab : Local s t) (bc : Local t u) : Local s u := by
  obtain ⟨first,q,h⟩ := ab
  obtain ⟨last,q',h'⟩ := bc
  exact ⟨first ++ last,by rw [q',q,List.append_assoc],h.trans h'⟩

theorem Local.alloc (s : State α) : Local s s.alloc :=
  ⟨[],(List.append_nil _).symm,Change.unchanged (Nat.le_succ _) s.alloc_preserves⟩

theorem Local.subscribe {id : Nat} {k : α} (h : s.subscribe id k = some t) :
    Local s t := by
  cases old : s.lookup id with
  | none => unfold State.subscribe at h; rw [old] at h; cases h
  | some p =>
    cases p with
    | settled r =>
      rw [State.subscribe_settled old k] at h
      cases h
      exact ⟨[(k,r)],rfl,Change.unchanged (Nat.le_refl _) (fun _ _ => rfl)⟩
    | pending ks =>
      rw [State.subscribe_pending old k] at h
      cases h
      refine ⟨[],(List.append_nil _).symm,Nat.le_refl _,?_,?_⟩
      · intro other r _ settled
        by_cases same : id = other
        · subst other; rw [old] at settled; cases settled
        · rw [s.put_other _ _ _ same,settled]
      · intro other waiting _ found
        left
        by_cases same : id = other
        · subst other; rw [old] at found; cases found
          exact ⟨[k],s.put_here id _⟩
        · exact ⟨[],by rw [List.append_nil,s.put_other _ _ _ same,found]⟩

theorem Local.settle {id : Nat} {r : Outcome} (h : s.settle id r = some t) :
    Local s t := by
  cases old : s.lookup id with
  | none => unfold State.settle at h; rw [old] at h; cases h
  | some p =>
    cases p with
    | settled prev =>
      rw [State.settle_ignored old r] at h
      cases h
      exact refl _
    | pending ks =>
      cases ok : r.supported with
      | false =>
        unfold State.settle at h
        rw [old] at h
        change (guard (r.supported = true) >>= fun _ => some (s.notify id ks r)) = _ at h
        rw [ok] at h
        cases h
      | true =>
        rw [State.settle_pending old r ok] at h
        cases h
        refine ⟨jobs ks r,rfl,Nat.le_refl _,?_,?_⟩
        · intro other v _ settled
          by_cases same : id = other
          · subst other; rw [old] at settled; cases settled
          · rw [s.notify_preserves _ _ _ _ same,settled]
        · intro other waiting _ found
          by_cases same : id = other
          · subst other; rw [old] at found; cases found
            exact .inr ⟨r,[],[],ok,s.put_here id _,(List.append_nil _).symm⟩
          · exact .inl ⟨[],by rw [List.append_nil,s.notify_preserves _ _ _ _ same,found]⟩

-- A handler runs after the head has been removed. Such removal neither
-- changes promise identities nor notifies any subscribers.
theorem Local.after_pop {tail : List (Job α)}
    (h : Local { s with queue := tail } t) :
    ∃ added, t.queue = tail ++ added ∧ Change s t added := by
  obtain ⟨added,q,step⟩ := h
  exact ⟨added,q,step.fresh,step.retain,step.waiting⟩

-- At a drained boundary every job enqueued during this execution has run.
-- Nothing in the statement assumes settlement of every pending promise.
theorem change_history {S : Type} {e : Engine S (Job α)}
    {first last : S} {history : List (Job α)} (view : S → State α)
    (queue : ∀ w, e.queue w = (view w).queue)
    (one : ∀ w v j js, e.queue w = j :: js → e.handle (e.pop w) j = some v →
      Local { (view w) with queue := js } (view v))
    (steps : Runs e first history last) :
    ∃ added, history = (view first).queue ++ added ∧ Change (view first) (view last) added := by
  induction steps with
  | idle q =>
    rw [queue] at q
    exact ⟨[],by rw [q]; rfl,Change.refl _⟩
  | next q h _ ih =>
    obtain ⟨now,enqueued,step⟩ := (one _ _ _ _ q h).after_pop
    obtain ⟨later,consumed,rest⟩ := ih
    refine ⟨now ++ later,?_,step.trans rest⟩
    rw [queue] at q
    rw [q,consumed,enqueued,List.append_assoc]
    rfl

end JsProof.Test262.Async
