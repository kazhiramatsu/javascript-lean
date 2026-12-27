import Test262AsyncPatternThrowPrepare

/-! A precise first-failure lemma for arbitrary finite sequences of
    effectful actions. Unsupported execution never witnesses a throw. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncPatternThrow
open Destructuring (Action commands Sequence normal_bind abrupt_bind unknown_bind)

theorem abrupt_iff {a : Action α} {k : α → Action β} {s t : Store} {e : Runtime.Error} :
    (a >>= k).run s = some (.error e,t) ↔
    a.run s = some (.error e,t) ∨
    ∃ x u, a.run s = some (.ok x,u) ∧ (k x).run u = some (.error e,t) := by
  constructor
  · intro bad
    cases first : a.run s with
    | none => rw [unknown_bind first] at bad; cases bad
    | some pair =>
      rcases pair with ⟨out,u⟩
      cases out with
      | error actual =>
        rw [abrupt_bind first] at bad
        cases bad
        exact .inl rfl
      | ok x =>
        rw [normal_bind first] at bad
        exact .inr ⟨x,u,rfl,bad⟩
  · rintro (bad|⟨x,u,first,bad⟩)
    · exact abrupt_bind bad _
    · rw [normal_bind first]
      exact bad

theorem seq_abrupt_iff {f : α → Action Unit} {xs : List α} {s t : Store} {e : Runtime.Error} :
    (commands f xs).run s = some (.error e,t) ↔
      ∃ before item after u, xs = before ++ item :: after ∧
        Sequence f s before u ∧ (f item).run u = some (.error e,t) := by
  induction xs generalizing s with
  | nil =>
    constructor
    · intro bad; cases bad
    · rintro ⟨(_|⟨_,_⟩),_,_,_,bad,_⟩ <;> cases bad
  | cons x xs ih =>
    rw [commands,abrupt_iff]
    constructor
    · rintro (bad|⟨_,u,first,more⟩)
      · exact ⟨[],x,xs,s,rfl,.done,bad⟩
      · obtain ⟨pre,y,post,v,eq,ok,bad⟩ := ih.mp more
        exact ⟨x::pre,y,post,v,congrArg (x :: ·) eq,.cons first ok,bad⟩
    · rintro ⟨before,item,after,u,eq,ok,bad⟩
      cases before with
      | nil =>
        cases ok
        cases eq
        exact .inl bad
      | cons head tail =>
        rw [List.cons_append] at eq
        cases eq
        cases ok with
        | cons first rest =>
          exact .inr ⟨(),_,first,ih.mpr ⟨tail,item,after,u,rfl,rest,bad⟩⟩

theorem bind_run_assoc (a : Action α) (f : α → Action β) (g : β → Action γ) (s : Store) :
    ((a >>= f) >>= g).run s = (a >>= fun v => f v >>= g).run s := by
  change ((a.bind f).bind g).run s = (a.bind _).run s
  rw [Action.bind,Action.bind,Action.bind]
  dsimp only
  cases a.run s with
  | none => rfl
  | some pair => rcases pair with ⟨out,_⟩; cases out <;> rfl

theorem bind_run_congr {a : Action α} {f g : α → Action β} {s : Store}
    (same : ∀ v u, (f v).run u = (g v).run u) :
    (a >>= f).run s = (a >>= g).run s := by
  cases start : a.run s with
  | none => rw [unknown_bind start,unknown_bind start]
  | some pair =>
    rcases pair with ⟨out,u⟩
    cases out with
    | error => rw [abrupt_bind start,abrupt_bind start]
    | ok v => rw [normal_bind start,normal_bind start]; exact same _ _

end JsProof.Test262.AsyncPatternThrow
