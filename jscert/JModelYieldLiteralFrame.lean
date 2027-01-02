import JModelYieldLiteralRegExp

/-!
The older relational test constrains the updated heap and three fields. Reconstruct the deterministic execution and state exactly which other fields it preserves.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.LiteralClient
open Test262 Objects
open GeneratorMeta (V key flag)
open YieldLiteral (Memory Form)
open Flow (Runs)
open Flow.Linear (Code machine effect)
open Test262.RegExpContext (Literal Invoked)
open Test262.RegExpContext.ContextFlow (run_effect run_iff)
open Flow.Linear (projection lift_eq sequence)

open YieldLiteral (Examined)

variable {m t u : Memory} {form : Form} {v y : V}

theorem rebuild {rx : Literal} {subject : Values.Text} {i : ObjectId}
    {a : RegExpCore.AnswerId} {h : StringScripts.World}
    (receiver : m.pattern = some i)
    (flags : StringFlags.original m.realm.scope i = some rx.flags)
    (inv : Invoked rx.rule i .test (.text subject) m.realm.heap (.normal a,h)) :
    Runs machine (examine (.regexp rx subject) (.object i)) m (flag a.isSome) (heap.put m h) := by
  have call := Flow.Linear.runs_iff.mp (run_iff.mpr inv)
  rw [run_effect] at call
  rw [Flow.Linear.runs_iff,examine_eq,YieldLiteral.examine,YieldLiteral.test,
    decide_eq_true receiver,decide_eq_true flags,call]
  rfl

theorem executed_iff :
    Runs machine (examine form v) m y t ↔ Examined form m v y t ∧ Preserved m t := by
  constructor
  · intro ran
    refine ⟨?_,preserved ran⟩
    rw [Flow.Linear.runs_iff,examine_eq] at ran
    exact YieldLiteral.examined ran
  · rintro ⟨run,same⟩
    cases run with
    | template => exact .done
    | test rx flags called a b c =>
      obtain ⟨scope,pat,it,next⟩ := same
      have eq : heap.put m t.realm.heap = t := by
        unfold heap Flow.Linear.projection
        dsimp only
        rw [← scope,← pat,← it,← next,← a,← b,← c]
      rw [← eq]
      exact rebuild rx flags called

theorem drift {rx : Literal} {subject : Values.Text} {i : ObjectId}
    (legacy : Examined (.regexp rx subject) m (.object i) y t) :
    ∃ u, Examined (.regexp rx subject) m (.object i) y u ∧
      u.realm.heap = t.realm.heap ∧ u.iterator ≠ m.iterator ∧
      ¬ Runs machine (examine (.regexp rx subject) (.object i)) m y u := by
  cases legacy with
  | test r f call a b c =>
    refine ⟨{t with iterator := m.iterator+1},.test r f call a b c,rfl,
      Nat.succ_ne_self _,?_⟩
    intro h
    exact Nat.succ_ne_self _ (preserved h).2.2.1

end JsProof.JSCert.Registered.LiteralClient
