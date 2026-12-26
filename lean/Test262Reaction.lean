
/-!
Finite FIFO executions for test profiles with promise jobs. A boundary
state can still contain pending promises when no jobs remain. The host
checks completion separately. The trace stores each actual head, and the
handler receives the state after removal.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Reactions

structure Engine (S J : Type) where
  queue : S → List J
  pop : S → S
  handle : S → J → Option S

variable {S J : Type}

def Engine.step (e : Engine S J) (s : S) : Option S := do
  let j ← (e.queue s).head?
  e.handle (e.pop s) j

def Engine.run (e : Engine S J) (s : S) : Nat → Option S
  | 0 => if (e.queue s).isEmpty then some s else none
  | n+1 => do
    if (e.queue s).isEmpty then return s
    e.run (← e.step s) n

inductive Runs (e : Engine S J) : S → List J → S → Prop where
  | idle {s} : e.queue s = [] → Runs e s [] s
  | next {s t u j js history} : e.queue s = j :: js →
      e.handle (e.pop s) j = some t → Runs e t history u → Runs e s (j :: history) u

variable {e : Engine S J} {s t u : S} {history : List J}

theorem Engine.idle {eng : Engine S J} (empty : eng.queue s = []) (n : Nat) :
    eng.run s n = some s := by
  cases n <;> rw [Engine.run,empty] <;> rfl

theorem Engine.next {eng : Engine S J} {j js} (q : eng.queue s = j :: js) (n : Nat) :
    eng.run s (n+1) = (eng.handle (eng.pop s) j >>= fun w => eng.run w n) := by
  rw [Engine.run,Engine.step,q]
  rfl

theorem Engine.sound {eng : Engine S J} {n} (run : eng.run s n = some t) :
    ∃ jobs, Runs eng s jobs t ∧ jobs.length ≤ n := by
  induction n generalizing s with
  | zero =>
    cases q : eng.queue s with
    | nil => rw [idle q] at run; cases run; exact ⟨[],.idle q,Nat.le_refl 0⟩
    | cons j js => rw [Engine.run,q] at run; cases run
  | succ n ih =>
    cases q : eng.queue s with
    | nil => rw [idle q] at run; cases run; exact ⟨[],.idle q,Nat.zero_le _⟩
    | cons j js =>
      rw [next q] at run
      cases job : eng.handle (eng.pop s) j with
      | none => rw [job] at run; cases run
      | some r =>
        rw [job] at run
        obtain ⟨tail,steps,len⟩ := ih run
        exact ⟨j :: tail,.next q job steps,Nat.succ_le_succ len⟩

theorem Runs.replay (h : Runs e s history t) (extra : Nat) :
    e.run s (history.length+extra) = some t := by
  induction h with
  | idle q => exact Engine.idle q _
  | next q job _ ih =>
    rw [List.length_cons,Nat.succ_add,Engine.next q,job]
    exact ih

theorem Runs.deterministic {other : List J} (a : Runs e s history t)
    (b : Runs e s other u) : history = other ∧ t = u := by
  induction a generalizing other u with
  | idle q =>
    cases b with
    | idle _ => exact ⟨rfl,rfl⟩
    | next q' _ _ => rw [q] at q'; cases q'
  | next q call _ ih =>
    cases b with
    | idle q' => rw [q] at q'; cases q'
    | next q' call' rest =>
      rw [q] at q'
      cases q'
      rw [call] at call'
      cases call'
      obtain ⟨rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl⟩

theorem Runs.budget (h : Runs e s history t) (n : Nat) :
    (∃ v, e.run s n = some v) ↔ history.length ≤ n := by
  constructor
  · rintro ⟨_,run⟩
    obtain ⟨other,r,l⟩ := Engine.sound run
    rw [(h.deterministic r).1]
    exact l
  · intro le
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    exact ⟨t,h.replay k⟩

theorem Runs.empty (h : Runs e s history t) : e.queue t = [] := by
  induction h with
  | idle q => exact q
  | next _ _ _ ih => exact ih

-- A postcondition can refer to the input state by closing over it in Inv.
theorem Runs.post (h : Runs e s history t) (Inv : S → Prop) (Post : S → Prop)
    (start : Inv s)
    (preserves : ∀ w v j js, Inv w → e.queue w = j :: js →
      e.handle (e.pop w) j = some v → Inv v)
    (finish : ∀ w, Inv w → e.queue w = [] → Post w) : Post t := by
  induction h with
  | idle q => exact finish _ start q
  | next q job _ ih => exact ih (preserves _ _ _ _ start q job)

theorem Runs.monotone {V : Type} (h : Runs e s history t) (view : S → V)
    (rel : V → V → Prop) (refl : ∀ a, rel a a)
    (trans : ∀ a b c, rel a b → rel b c → rel a c)
    (one : ∀ w v j js, e.queue w = j :: js →
      e.handle (e.pop w) j = some v → rel (view w) (view v)) :
    rel (view s) (view t) := by
  induction h with
  | idle _ => exact refl _
  | next q job _ ih => exact trans _ _ _ (one _ _ _ _ q job) ih

theorem Runs.events {A : Type} (h : Runs e s history t) (log : S → List A)
    (one : ∀ w v j js, e.queue w = j :: js →
      e.handle (e.pop w) j = some v → ∃ delta, log v = log w ++ delta) :
    ∃ delta, log t = log s ++ delta := by
  induction h with
  | idle _ => exact ⟨[],(List.append_nil _).symm⟩
  | next q job _ ih =>
    obtain ⟨first,hf⟩ := one _ _ _ _ q job
    obtain ⟨rest,hr⟩ := ih
    exact ⟨first ++ rest,by rw [hr,hf,List.append_assoc]⟩

theorem Runs.count (h : Runs e s history t) (counter : S → Nat)
    (one : ∀ w v j js, e.queue w = j :: js →
      e.handle (e.pop w) j = some v → counter v = counter w + 1) :
    counter t = counter s + history.length := by
  induction h with
  | idle _ => rfl
  | next q job _ ih =>
    rw [ih,one _ _ _ _ q job,List.length_cons,Nat.succ_add]
    rfl

end JsProof.Test262.Reactions
