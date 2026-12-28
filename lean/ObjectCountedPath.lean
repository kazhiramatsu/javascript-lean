import ObjectCountedLoopRun

/-!
An indexed state path fixes the final body state, even if the loop
overwrites intermediate results. The second loop can restart an
already declared counter by assignment without redeclaring it.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.CountedLoop
open Values

open TopLevel (Env globalWrite)
variable {S : Type} {key : Key} {limit : Nat} {body : Transition S}

def Along (limit : Nat) (body : Transition S) (states : Nat → S) :=
  ∀ i, i < limit → body i (states i) (states (i+1))

theorem Along.run {states : Nat → S} (path : Along limit body states)
    (strict : Bool) (small : limit ≤ 2^53) {i count : Nat} (bound : i + count = limit)
    {env : Env} (missing : TopLevel.find key env.locals = none) :
    ∃ out, Runs strict key limit body i (globalWrite env key (value i))
      (states i) out (states limit) ∧ Finished env key strict limit out := by
  induction count generalizing i env with
  | zero =>
    have eq : i = limit := bound
    subst i
    have stop : compare limit limit = false := by
      rw [compare,Number.natural_lt small small,decide_eq_false (Nat.lt_irrefl _)]
    exact ⟨_,.stop (TopLevel.read_script missing ..) stop,
      ⟨TopLevel.read_script missing ..,Object.own_put ..,keeps ..⟩⟩
  | succ n ih =>
    rw [Nat.add_succ,← Nat.succ_add] at bound
    have lt : i < limit := bound ▸ Nat.le_add_right (i+1) n
    have exact := Nat.le_trans (Nat.succ_le_of_lt lt) small
    have again : compare i limit = true := by
      rw [compare,Number.natural_lt (Nat.le_trans (Nat.le_succ i) exact) small,decide_eq_true lt]
    let next := globalWrite env key (value i)
    obtain ⟨out,steps,last⟩ := ih bound (env:=next) missing
    exact ⟨out,.more (TopLevel.read_script missing ..) again (path i lt) (exact_increment exact)
      (TopLevel.assign_script missing ..) steps, last.before (keeps ..)⟩

theorem Along.fresh {states : Nat → S} (path : Along limit body states)
    (strict : Bool) (small : limit ≤ 2^53) {env : Env}
    (missing : TopLevel.find key env.locals = none) (free : env.target.own key = none)
    (openForWrite : env.target.extensible = true) :
    ∃ start out, Declared env key strict 0 start ∧
      Runs strict key limit body 0 start (states 0) out (states limit) ∧
      Finished env key strict limit out := by
  obtain ⟨out,steps,last⟩ := path.run strict small (Nat.zero_add limit)
    (env:=globalWrite env key .undef) missing
  exact ⟨_,out,declared missing free openForWrite strict 0,steps,last.before (keeps ..)⟩

theorem Along.again {states : Nat → S} (path : Along limit body states)
    (strict : Bool) (small : limit ≤ 2^53) {env : Env}
    (missing : TopLevel.find key env.locals = none)
    {old : Value} (ready : env.target.own key = some (TopLevel.varProperty old)) :
    ∃ start out, env.assign (.script strict) key (value 0) = some start ∧
      Runs strict key limit body 0 start (states 0) out (states limit) ∧
      Finished env key strict limit out := by
  obtain ⟨out,steps,last⟩ := path.run strict small (Nat.zero_add limit) missing
  refine ⟨_,out,?_,steps,last⟩
  simp only [TopLevel.Env.assign,missing,ready,TopLevel.varProperty]
  rfl

end JsProof.Objects.CountedLoop
