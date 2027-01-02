import FlowPlan

/-!
Verification conditions for an arbitrary open program. Reads substitute
the current world, writes replace it, and every request has to justify
both the callee and the continuation. A handler may use a previously
proved summary or expand a request. Only nested expansions need a budget.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.Conditions

variable {W Q R A B : Type}

abbrev Handler (W Q R : Type) := Q → Post W R → W → Prop

def fold (handler : Handler W Q R) : Plan W Q R A → Post W A → W → Prop
  | .done a, post, s => post a s
  | .blocked _, _, _ => False
  | .read f, post, s => fold handler (f s) post s
  | .write u next, post, _ => fold handler next post u
  | .request q k, post, s => handler q (fun r u => fold handler (k r) post u) s

def Sound (m : System W Q R) (handler : Handler W Q R) : Prop :=
  ∀ q post s, handler q post s → wp m (.send q) post s

def expand (m : System W Q R) (handler : Handler W Q R) : Handler W Q R :=
  fun q post s => m.permit q s ∧ fold handler (m.expand q) post s

def budget (m : System W Q R) : Nat → Handler W Q R
  | 0 => fun _ _ _ => False
  | n+1 => expand m (budget m n)

def check (m : System W Q R) (depth : Nat) := @fold W Q R A (budget m depth)

variable {m : System W Q R} {handler : Handler W Q R} {p : Plan W Q R A}
  {post : Post W A} {s t : W} {a : A} {n : Nat}

theorem fold_sound (valid : Sound m handler) (goal : fold handler p post s) : wp m p post s := by
  induction p generalizing s with
  | done v => exact ⟨v,s,.done,goal⟩
  | blocked => exact False.elim goal
  | read f ih =>
    obtain ⟨v,t,ran,out⟩ := ih s goal
    exact ⟨v,t,.read ran,out⟩
  | write u next ih =>
    obtain ⟨v,t,ran,out⟩ := ih (s := u) goal
    exact ⟨v,t,.write ran,out⟩
  | request q k ih =>
    rw [fold] at goal
    obtain ⟨r,u,call,rest⟩ := valid q _ s goal
    obtain ⟨ok,body⟩ := Runs.send_iff.mp call
    obtain ⟨v,t,ran,out⟩ := ih r rest
    exact ⟨v,t,.request ok body ran,out⟩

theorem expanded (valid : Sound m handler) : Sound m (expand m handler) := by
  intro q post s gate
  exact wp.send_iff.mpr ⟨gate.1,fold_sound valid gate.2⟩

theorem permitted (m : System W Q R) (depth : Nat) : Sound m (budget m depth) := by
  induction depth with
  | zero => intro _ _ _ goal; exact False.elim goal
  | succ _ ih => exact expanded ih

theorem sound (goal : check m n p post s) : wp m p post s :=
  fold_sound (permitted m n) goal

theorem complete (ran : Runs m p s a t) :
    ∃ depth, ∀ n ≥ depth, ∀ goal : Post W A, goal a t → check m n p goal s := by
  induction ran with
  | done => exact ⟨0,fun _ _ _ out => out⟩
  | read _ ih | write _ ih =>
    obtain ⟨n,apply⟩ := ih
    exact ⟨n,fun k ok goal out => apply k ok goal out⟩
  | request allowed _ _ first rest =>
    obtain ⟨l,left⟩ := first
    obtain ⟨r,right⟩ := rest
    refine ⟨max (l+1) r,?_⟩
    intro n enough goal out
    have both := Nat.max_le.mp enough
    cases n with
    | zero => exact absurd both.1 (Nat.not_succ_le_zero l)
    | succ k =>
      rw [check,fold,budget,expand]
      exact ⟨allowed,left k (Nat.le_of_succ_le_succ both.1) _ (right _ both.2 goal out)⟩

theorem exact : (∃ n, check m n p post s) ↔ wp m p post s := by
  constructor
  · rintro ⟨_,proof⟩; exact sound proof
  · rintro ⟨_,_,ran,out⟩
    obtain ⟨n,enough⟩ := complete ran
    exact ⟨n,enough n (Nat.le_refl _) post out⟩

/-- Stop at a request and leave a separate proof goal for it. This
allows a loop invariant or a previously established function summary
to discharge the request at any depth. -/
def defer (m : System W Q R) : Handler W Q R :=
  fun q goal u => wp m (.send q) goal u

theorem defer_sound (m : System W Q R) : Sound m (defer m) := fun _ _ _ proof => proof

theorem fold_iff : fold (defer m) p post s ↔ wp m p post s := by
  refine ⟨fold_sound (defer_sound m),?_⟩
  rintro ⟨v,u,ran,result⟩
  induction ran with
  | done => exact result
  | read _ ih | write _ ih => exact ih result
  | request allowed body _ _ rest =>
    exact ⟨_,_,Runs.send_iff.mpr ⟨allowed,body⟩,rest result⟩

theorem bind {k : A → Plan W Q R B} {goal : Post W B} :
    fold (defer m) (p.bind k) goal s ↔
      fold (defer m) p (fun v u => fold (defer m) (k v) goal u) s := by
  rw [fold_iff,fold_iff,wp.bind_iff]
  exact ⟨fun h => h.consequence (fun _ _ x => fold_iff.mpr x),
    fun h => h.consequence (fun _ _ x => fold_iff.mp x)⟩

/-- A derived summary can handle a request selectively. Unmatched
requests still require their ordinary proof with the same policy. -/
def choose (first other : Handler W Q R) : Handler W Q R :=
  fun q goal s => first q goal s ∨ other q goal s

theorem choose_sound {other : Handler W Q R} (left : Sound m handler) (right : Sound m other) :
    Sound m (choose handler other) :=
  fun q goal u proof => Or.elim proof (left q goal u) (right q goal u)

theorem step_iff {q : Q} {goal : Post W R} :
    defer m q goal s ↔ m.permit q s ∧ fold (defer m) (m.expand q) goal s := by
  rw [defer,wp.send_iff,fold_iff]

end JsProof.Flow.Conditions
