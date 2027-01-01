import FlowProxyKeyRules
import FlowCoercionKey

/-!
These invariants apply to every finite execution, even without an
external conversion model or an assumption about callees' results.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.SourceConversion
open Objects (Outcome)
open Objects.Conversion (Operations Hint Attempts Ordinary candidate)
open Objects.Conversion.Exotic (absent argument)
open Proxy (Agrees lift)
variable {sys : Machine} {s t : World} {op : Operations Slots} {m : Module}
  {i : Nat} {k : Key} {r : Reply} {x : Val} {hint : Hint} {pref : Option Hint}

open Objects.Conversion (IsPrimitive)
variable {v : Val}

theorem attempt_value (done : Runs sys (attempt m i k) s (.ok (some v)) t) :
    IsPrimitive v := by
  rw [attempt] at done
  obtain ⟨fn,u,_,used⟩ := Proxy.bind_ok done
  rw [Runs.read_iff] at used
  split at used
  · obtain ⟨value,_,_,ok⟩ := Proxy.bind_ok used
    cases value with
    | object => cases ok
    | _ => cases ok; trivial
  · cases used

theorem ordinary_value (done : Runs sys (ordinary m i hint) s (.ok v) t) :
    IsPrimitive v := by
  rw [ordinary] at done
  obtain ⟨first,u,result,after⟩ := Proxy.bind_ok done
  cases first with
  | some value => cases after; exact attempt_value result
  | none =>
    obtain ⟨second,_,found,accepted⟩ := Proxy.bind_ok after
    cases second with
    | none => cases accepted
    | some value => cases accepted; exact attempt_value found

theorem primitive_value (done : Runs sys (primitive m pref x) s (.ok v) t) :
    IsPrimitive v := by
  cases x with
  | primitive | symbol => cases done; trivial
  | object i =>
    rw [primitive] at done
    obtain ⟨fn,u,_,branch⟩ := Proxy.bind_ok done
    rw [exotic] at branch
    split at branch
    · exact ordinary_value branch
    rw [Runs.read_iff] at branch
    split at branch
    · obtain ⟨result,_,_,ok⟩ := Proxy.bind_ok branch
      cases result with
      | object => cases ok
      | _ => cases ok; trivial
    · cases branch

theorem cannot_return_object {j : Nat} :
    ¬Runs sys (primitive m pref x) s (.ok (.object j)) t :=
  fun h => primitive_value h

theorem key_result (done : Runs sys (Act.toKey m x) s (.ok k) t) :
    ∃ v, Runs sys (primitive m (some .string) x) s (.ok v) t ∧
      IsPrimitive v ∧ propertyKey v = some k := by
  rw [key_plan] at done
  obtain ⟨v,u,converted,result⟩ := Proxy.bind_ok done
  rw [commit] at result
  split at result
  · rename_i _ hit
    cases result
    exact ⟨v,converted,primitive_value converted,hit⟩
  · cases result

end JsProof.Flow.SourceConversion
