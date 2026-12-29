import ObjectTypedStaticRun

/-!
Constructor precedence, method and callback order, and adequacy
of the bounded evaluator for the unbounded operational relation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Static
open Values

open Iteration (Record Move)
open Assignment.Closing (Hooks)
open Keyed.Constructor (Reason)
open Species (number)
variable {S : Type}

variable {ops : Ops S} {ctx : Context} {h t : Heap S} {p q : Frame} {out : End S} {n : Nat}

theorem sound (ok : run ctx ops n h p = some out) : Runs ctx ops h p out := by
  induction n generalizing h p with
  | zero => cases ok
  | succ _ ih =>
    rw [run] at ok
    cases done : stopped p with
    | some status => cases p <;> cases done;cases ok;exact .stop
    | none =>
      rw [done] at ok
      obtain ⟨⟨_,_⟩,one,rest⟩ := Assign.bind_some_iff.mp ok
      exact .next (tick_iff.mp one) (ih rest)

theorem Runs.complete (steps : Runs ctx ops h p out) :
    ∃ min, ∀ n, min ≤ n → run ctx ops n h p = some out := by
  induction steps with
  | stop =>
    refine ⟨1,?_⟩
    intro n bound
    cases n with
    | zero => cases bound
    | succ => rfl
  | @next h p t q out one _ ih =>
    obtain ⟨min,done⟩ := ih
    refine ⟨min+1,?_⟩
    intro n bound
    cases n with
    | zero => cases bound
    | succ n =>
      have live : stopped p = none := by cases p <;> first | rfl | cases one
      rw [run,live]
      exact Assign.bind_some_iff.mpr ⟨_,tick_iff.mpr one,done n (Nat.le_of_succ_le_succ bound)⟩

theorem Runs.unique {other : End S} (a : Runs ctx ops h p out) (b : Runs ctx ops h p other) :
    out = other := by
  obtain ⟨n,left⟩ := a.complete
  obtain ⟨m,right⟩ := b.complete
  exact Option.some.inj ((left (n+m) (Nat.le_add_right _ _)).symm.trans
    (right (n+m) (Nat.le_add_left _ _)))

theorem invalid_ctor (bad : constructor ops h ctx.ctor = false) :
    Runs ctx ops h .start ⟨.ctor,.typeError,h⟩ := by
  refine .next (q:=.stop .ctor .typeError) ?_ .stop
  rw [Step,action,bad,ite_eq_right (by decide)]
  exact ⟨rfl,rfl⟩

theorem invalid_mapper {src mapper arg symbol}
    (valid : constructor ops h ctx.ctor = true)
    (m : ctx.args = .from src mapper arg symbol)
    (provided : mapper ≠ .undef) (bad : callable ops h mapper = false) :
    Runs ctx ops h .start ⟨.mapper,.typeError,h⟩ := by
  refine .next (q:=.stop .mapper .typeError) ?_ .stop
  rw [Step,action,ite_eq_left valid,m]
  unfold begin
  dsimp only
  rw [ite_eq_left (show mapper ≠ .undef ∧ callable ops h mapper = false from ⟨provided,bad⟩)]
  exact ⟨rfl,rfl⟩

theorem successful {w : Witness} {candidate : Value} :
    validateResult ops h n candidate = .normal w ↔
    validate (ops.slots h) (ops.load h) candidate = .normal w ∧
      ∃ k, w.length = some k ∧ n ≤ k := by
  unfold validateResult
  cases present : validate (ops.slots h) (ops.load h) candidate with
  | typeError | throwValue =>
    constructor
    · intro fail;cases fail
    · rintro ⟨fail,_⟩;cases fail
  | normal a =>
    rw [inspected,Species.checked]
    constructor
    · rintro ⟨rfl,ok⟩;exact ⟨rfl,ok.length⟩
    · rintro ⟨same,size⟩;cases same;exact ⟨rfl,size,rfl⟩

theorem after_exhaustion {r acc} (done : Iteration.Moved ops.hooks true r h (.exhausted,t)) :
    Step ctx ops h (.collect r acc) t (.build (.dense acc.reverse)) :=
  ⟨.exhausted,done,rfl⟩

theorem failed_pull {r acc site why}
    (failed : Iteration.Moved ops.hooks true r h (.failed site why,t)) :
    Runs ctx ops h (.collect r acc) ⟨.pull site,why.completion,t⟩ :=
  .next (q:=.stop (.pull site) why.completion) ⟨.failed site why,failed,rfl⟩ .stop

theorem bad_constructor {id route err}
    (kind : ctx.ctor = .object id) (small : Route.size route ≤ ArraySearch.limit)
    (fail : ops.construct h id [number route.size] = some (.throwValue err,t)) :
    Runs ctx ops h (.build route) ⟨.construct,.throwValue err,t⟩ := by
  refine .next (q:=.stop .construct (.throwValue err)) ?_ .stop
  rw [Step,action,ite_eq_left small,kind]
  exact ⟨.throwValue err,fail,rfl⟩

theorem map_step {id i rest x self fn src sym answer}
    (called : ctx.args = .from src (.object fn) self sym)
    (active : ops.hooks.callable h fn = true)
    (did : ops.hooks.call fn self [x,number i] h = (.normal answer,t)) :
    Step ctx ops h (.map id i rest x) t (.write id i rest answer) := by
  rw [Step,action,called]
  refine ⟨.normal answer,?_,rfl⟩
  change call ops h self [x,number i] (.object fn) = _
  rw [call,ite_eq_left active,did]

theorem write_error {id i rest x err}
    (fail : ops.put h id i x = some (.throwValue err,t)) :
    Runs ctx ops h (.write id i rest x) ⟨.put,.throwValue err,t⟩ :=
  .next (q:=.stop .put (.throwValue err)) ⟨.throwValue err,fail,rfl⟩ .stop

end JsProof.Objects.TypedArrays.Static
