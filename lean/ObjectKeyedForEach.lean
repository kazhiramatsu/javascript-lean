import ObjectKeyedVisit

/-!
An unbounded forEach relation parameterized by callback and store.
Lookup occurs again after every normal callback. A callback error
terminates the traversal immediately, retaining its final store.
Fuel exhaustion has no interpretation as an ECMAScript result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Keyed
open Values

structure History (S E : Type) where
  log : List Entry
  error : Option E
  state : S

variable {S E : Type}

def History.prepend (r : History S E) (e : Entry) : History S E := {r with log := e::r.log}

abbrev Callback (S E : Type) := S → Entry → Option (Option E × S)

def walk (read : S → Option Table) (callback : Callback S E)
    (s : S) (i : Nat) : Nat → Option (History S E)
  | 0 => none
  | fuel+1 => do
    let xs ← read s
    match advance xs (.openAt i) with
    | .done => return ⟨[],none,s⟩
    | .yield e j =>
      let (err,t) ← callback s e
      match err with
      | some fault => return ⟨[e],some fault,t⟩
      | none =>
        let next ← walk read callback t j fuel
        return next.prepend e

inductive ForEach (read : S → Option Table) (callback : Callback S E) :
    S → Nat → History S E → Prop
  | finish : read s = some xs → Advanced xs (.openAt i) .done →
      ForEach read callback s i ⟨[],none,s⟩
  | abrupt : read s = some xs → Advanced xs (.openAt i) (.yield e j) →
      callback s e = some (some fault,t) → ForEach read callback s i ⟨[e],some fault,t⟩
  | more : read s = some xs → Advanced xs (.openAt i) (.yield e j) →
      callback s e = some (none,t) → ForEach read callback t j r →
      ForEach read callback s i (r.prepend e)

variable {read : S → Option Table} {callback : Callback S E} {s t : S}
  {i budget : Nat} {r q : History S E}

def History.cost (r : History S E) : Nat := (if r.error.isSome then 0 else 1) + r.log.length

theorem walk_sound (ok : walk read callback s i budget = some r) :
    ForEach read callback s i r ∧ r.cost ≤ budget := by
  induction budget generalizing s i r with
  | zero => cases ok
  | succ fuel ih =>
    rw [walk] at ok
    obtain ⟨xs,found,ok⟩ := Assign.bind_some_iff.mp ok
    dsimp only at ok
    cases step : advance xs (.openAt i) with
    | done =>
      rw [step] at ok
      cases ok
      exact ⟨.finish found (advance_iff.mp step),Nat.succ_le_succ (Nat.zero_le _)⟩
    | yield e j =>
      rw [step] at ok
      obtain ⟨⟨err,t⟩,called,ok⟩ := Assign.bind_some_iff.mp ok
      cases err with
      | some fault =>
        cases ok
        exact ⟨.abrupt found (advance_iff.mp step) called,Nat.succ_le_succ (Nat.zero_le _)⟩
      | none =>
        obtain ⟨_,more,done⟩ := Assign.bind_some_iff.mp ok
        cases done
        obtain ⟨ran,bound⟩ := ih more
        exact ⟨.more found (advance_iff.mp step) called ran,Nat.succ_le_succ bound⟩

theorem ForEach.complete (ok : ForEach read callback s i r) (large : r.cost ≤ budget) :
    walk read callback s i budget = some r := by
  induction ok generalizing budget with
  | finish found step =>
    cases budget with
    | zero => exact False.elim (Nat.not_succ_le_zero _ large)
    | succ =>
      rw [walk]
      refine Assign.bind_some_iff.mpr ⟨_,found,?_⟩
      dsimp only
      rw [advance_iff.mpr step];rfl
  | abrupt found step called =>
    cases budget with
    | zero => exact False.elim (Nat.not_succ_le_zero _ large)
    | succ =>
      rw [walk]
      refine Assign.bind_some_iff.mpr ⟨_,found,?_⟩
      dsimp only
      rw [advance_iff.mpr step]
      exact Assign.bind_some_iff.mpr ⟨_,called,rfl⟩
  | more found step called _ ih =>
    cases budget with
    | zero => exact False.elim (Nat.not_succ_le_zero _ large)
    | succ =>
      rw [walk]
      refine Assign.bind_some_iff.mpr ⟨_,found,?_⟩
      dsimp only
      rw [advance_iff.mpr step]
      exact Assign.bind_some_iff.mpr ⟨_,called,Assign.bind_some_iff.mpr
        ⟨_,ih (Nat.le_of_succ_le_succ large),rfl⟩⟩

theorem walk_iff : walk read callback s i budget = some r ↔
    ForEach read callback s i r ∧ r.cost ≤ budget :=
  ⟨walk_sound,fun ok => ok.1.complete ok.2⟩

theorem forEach_iff :
    ForEach read callback s i r ↔ ∃ fuel, walk read callback s i fuel = some r :=
  ⟨fun ok => ⟨_,ok.complete (Nat.le_refl _)⟩,fun ⟨_,ok⟩ => (walk_sound ok).1⟩

theorem ForEach.deterministic (a : ForEach read callback s i r)
    (b : ForEach read callback s i q) : r = q := by
  have first := a.complete (Nat.le_max_left _ q.cost)
  have second := b.complete (Nat.le_max_right r.cost _)
  exact Option.some.inj (first.symm.trans second)


theorem ForEach.unchanged {xs : Table} (ok : ForEach read callback s i r)
    (normal : r.error = none) (initial : read s = some xs)
    (stable : ∀ a b e, callback a e = some (none,b) → read b = read a) :
    Visits xs (.openAt i) r.log := by
  induction ok with
  | finish found step =>
    cases Option.some.inj (found.symm.trans initial)
    exact .stop step
  | abrupt => cases normal
  | more found step called _ ih =>
    cases Option.some.inj (found.symm.trans initial)
    exact .more step (ih normal ((stable _ _ _ called).trans initial))

theorem ForEach.last_error {fault : E} (ok : ForEach read callback s i r)
    (failed : r.error = some fault) :
    ∃ before e a, r.log = before ++ [e] ∧ callback a e = some (some fault,r.state) := by
  induction ok with
  | finish => cases failed
  | abrupt _ _ called =>
    cases failed
    exact ⟨[],_,_,rfl,called⟩
  | @more _ _ _ e _ _ _ _ _ _ _ ih =>
    obtain ⟨before,last,a,log,raised⟩ := ih failed
    exact ⟨e::before,last,a,congrArg (List.cons e) log,raised⟩

end JsProof.Objects.Keyed
