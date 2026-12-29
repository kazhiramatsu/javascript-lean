import Test262IteratorCrossBrandSetup

/-! GetValue of the callee precedes ArgumentListEvaluation. A missing
throw property on the helper prototype makes the base of .call undefined,
so a generator expression in argument position must not be invoked. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorCrossBrand
open Objects
open Iteration.CrossBrand
open GeneratorMeta (key guarded)
open IteratorTrace (Memory)
open IteratorPlan (staticRead static_get)
open Iteration.Indexed (read get_data)

def attempt (h : Memory) (b : Brand) (x : Argument) (m : Method) :
    Option (Failure × Memory) := do
  let v ← read h (prototype b) (key m.label)
  match method b m with
  | none =>
    guard (decide (v = .undef))
    return (.undefinedBase,h)
  | some fn =>
    guard (decide (v = .object fn))
    guard (decide (staticRead h fn (key "call") = some (.object callId)))
    let (slots,t) ← evaluate h x
    let cause ← failure b m slots
    return (cause,t)

inductive Failed (h : Memory) (b : Brand) (x : Argument) (m : Method) : Failure → Memory → Prop where
  | callee : method b m = none → Read h (prototype b) (key m.label) .undef →
      (∀ ops, (Assign.toObject .undef).run ops h = some ⟨.typeError,h,[]⟩) →
      Failed h b x m .undefinedBase h
  | called {fn slots t reason} : method b m = some fn →
      Read h (prototype b) (key m.label) (.object fn) →
      Read h fn (key "call") (.object callId) → Evaluated h x slots t →
      Rejected b m slots reason → Failed h b x m reason t

theorem failed {h b x m cause t} (ok : attempt h b x m = some (cause,t)) :
    Failed h b x m cause t := by
  obtain ⟨v,access,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next miss =>
    obtain ⟨_,test,done⟩ := Assign.bind_some_iff.mp rest
    rw [of_decide_eq_true (guarded test)] at access
    cases done
    exact .callee miss (get_data access) (fun _ => rfl)
  next fn found =>
    obtain ⟨_,test,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,call,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨slots,u⟩,arg,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨err,rejected,done⟩ := Assign.bind_some_iff.mp rest
    rw [of_decide_eq_true (guarded test)] at access
    cases done
    exact .called found (get_data access) (static_get (of_decide_eq_true (guarded call)))
      (evaluated arg) (failure_iff.mp rejected)

theorem throw_skips_argument {h : Memory} (x : Argument)
    (unavailable : read h (prototype .helper) (key "throw") = some .undef) :
    attempt h .helper x .raise = some (.undefinedBase,h) := by
  rw [attempt,show Method.raise.label = "throw" from rfl,unavailable]
  rfl

theorem generator_not_allocated {h x cause t}
    (ok : Failed h .helper x .raise cause t) : cause = .undefinedBase ∧ t = h := by
  cases ok with
  | callee => exact ⟨rfl,rfl⟩
  | called lookup => cases lookup

end JsProof.Test262.IteratorCrossBrand
