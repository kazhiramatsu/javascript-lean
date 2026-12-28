import ObjectIteratorIndexedData

/-!
Collect a completed sequence of iterator results. Advancing always
checks done before accessing value. Exhausting the recursion budget
is rejected, including when the final done result would be omitted.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

namespace Indexed
variable {S : Type}

open IteratorResult (doneKey valueKey)

def collect (ops : Ops S) : Nat → World S → Option (List Value × World S)
  | 0,_ => none
  | fuel+1,w => do
    let (j,t) ← next ops w
    let .primitive (.flag done) ← read t.heap j doneKey | none
    if done then return ([],t)
    let v ← read t.heap j valueKey
    let (vs,u) ← collect ops fuel t
    return (v::vs,u)

inductive Collected (ops : Ops S) : World S → List Value → World S → Prop where
  | stop (step : Step ops w (j,t))
      (exhausted : read t.heap j doneKey = some (.primitive (.flag true))) : Collected ops w [] t
  | more (step : Step ops w (j,t))
      (live : read t.heap j doneKey = some (.primitive (.flag false)))
      (value : read t.heap j valueKey = some v)
      (rest : Collected ops t vs z) : Collected ops w (v::vs) z

variable {ops : Ops S} {w z : World S} {vs : List Value} {fuel : Nat}

theorem collected (ok : collect ops fuel w = some (vs,z)) :
    Collected ops w vs z ∧ vs.length < fuel := by
  induction fuel generalizing w vs with
  | zero => cases ok
  | succ fuel ih =>
    obtain ⟨⟨j,t⟩,ran,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨d,got,rest⟩ := Assign.bind_some_iff.mp rest
    cases d with
    | primitive p =>
      cases p with
      | flag done =>
        cases done with
        | true =>
          cases rest
          exact ⟨.stop (step_iff.mp ran) got,Nat.zero_lt_succ _⟩
        | false =>
          obtain ⟨v,read,rest⟩ := Assign.bind_some_iff.mp rest
          obtain ⟨⟨_,_⟩,steps,eq⟩ := Assign.bind_some_iff.mp rest
          cases eq
          obtain ⟨tail,small⟩ := ih steps
          exact ⟨.more (step_iff.mp ran) got read tail,Nat.succ_lt_succ small⟩
      | _ => cases rest
    | _ => cases rest

theorem Collected.run (ok : Collected ops w vs z) (more : vs.length < fuel) :
    collect ops fuel w = some (vs,z) := by
  induction ok generalizing fuel with
  | stop step exhausted =>
    cases fuel with
    | zero => cases more
    | succ n =>
      rw [collect,step_iff.mpr step]
      dsimp only [Bind.bind,Option.bind]
      rw [exhausted]; rfl
  | more step live value _ ih =>
    cases fuel with
    | zero => cases more
    | succ n =>
      rw [collect,step_iff.mpr step]
      dsimp only [Bind.bind,Option.bind]
      rw [live]
      dsimp only
      rw [value]
      dsimp only
      rw [ih (Nat.lt_of_succ_lt_succ more)]
      rfl

theorem collect_iff : collect ops fuel w = some (vs,z) ↔
    Collected ops w vs z ∧ vs.length < fuel :=
  ⟨collected,fun h => h.1.run h.2⟩

theorem Collected.unique {xs u} (a : Collected ops w vs z) (b : Collected ops w xs u) :
    vs = xs ∧ z = u := by
  have l := a.run (Nat.lt_succ_of_le (Nat.le_add_right vs.length xs.length))
  have r := b.run (Nat.lt_succ_of_le (Nat.le_add_left xs.length vs.length))
  exact Prod.mk.inj (Option.some.inj (l.symm.trans r))

end Indexed

end JsProof.Objects.Iteration
