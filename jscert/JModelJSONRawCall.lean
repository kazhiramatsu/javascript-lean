import JModelJSONRawAllocate
import JModelJSONCall
import Test262JSONRaw
import FlowClassToPrimitive

/-!
Coercion precedes the grammar boundary. Symbols stop with TypeError.
Only a validated primitive obtains a frozen branded heap entry.
The rejecting branch preserves the exact domain of the existing rules.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONRawCall
open Test262 Test262.JSONRaw
open Values (Text)
open AsyncMachine (Ends)
open IsolatedRead (demand)

theorem render_iff {d xs} : Ends (demand (render d)) () xs () ↔ Stringified d xs := by
  rw [IsolatedRead.trace,IsolatedRead.asked]
  refine ⟨rendered,?_⟩
  intro h
  cases h with
  | integer given =>
    exact congrArg some ((BigIntRadix.render_iff ⟨by decide,by decide⟩).mpr given)
  | standard cast =>
    cases d with
    | big => cases cast
    | _ => exact JSONCall.spelling.mpr cast

def empty (a : Bool) : JSONEffect.Op Unit Objects.Value :=
  Flow.Coercion.ordinary (Flow.Coercion.methods emptyOps) (if a then 6 else 5) .string

theorem empty_iff {a xs} :
    Ends (empty a) emptyHeap (.normal (.primitive (.text xs))) emptyHeap ↔ FromEmpty a xs := by
  rw [AsyncMachine.relation]
  exact (Flow.Coercion.ordinary_iff (Flow.Coercion.models _ _) _ _).trans
    Objects.Conversion.ordinary_iff

inductive Converted : Argument → Option Text → Prop where
  | symbol : Converted (.symbol description) none
  | empty : Ends (empty a) emptyHeap (.normal (.primitive (.text xs))) emptyHeap →
      Converted (.empty a) (some xs)
  | plain : Ends (demand (render d)) () xs () → Converted (.plain d) (some xs)
  | number : Ends (demand (JSONDecimal.convert x)) () n () →
      Ends (demand (render (.number n))) () xs () → Converted (.number x) (some xs)

theorem converted {a source} : Converted a source ↔ Coerced a source := by
  constructor
  · intro h
    cases h with
    | symbol => exact .symbol
    | empty ran => exact .empty (empty_iff.mp ran)
    | plain ran => exact .plain (render_iff.mp ran)
    | number read ran =>
      rw [IsolatedRead.trace,IsolatedRead.asked] at read
      exact .number (JSONDecimal.convert_iff.mp read) (render_iff.mp ran)
  · intro h
    cases h with
    | symbol => exact .symbol
    | empty ran => exact .empty (empty_iff.mpr ran)
    | plain ran => exact .plain (render_iff.mpr ran)
    | number read ran =>
      exact .number (by rw [IsolatedRead.trace,IsolatedRead.asked]; exact JSONDecimal.convert_iff.mpr read)
        (render_iff.mpr ran)

inductive Call (s : Objects.JSONRaw.State) (arg : Argument) : Test262.JSONRaw.Result → Prop where
  | abrupt : Converted arg none → Call s arg .typeError
  | invalid : Converted arg (some xs) → (edges xs = false ∨ ¬ JSONShift.Validated xs) →
      Call s arg .syntaxError
  | made : Converted arg (some xs) → edges xs = true → JSONShift.Validated xs →
      JSONParsed.Produced xs (.primitive d) input → JSONRawAllocate.Built s xs i t →
      Call s arg (.made i t)

theorem call {s a out} : Call s a out ↔ Called s a out := by
  constructor
  · intro h
    cases h with
    | abrupt bad => exact .abrupt (converted.mp bad)
    | invalid read bad =>
      exact .parse (converted.mp read)
        (.bad (bad.imp_right fun no yes => no (JSONShift.validated.mpr yes)))
    | made read bound valid datum heap =>
      exact .parse (converted.mp read) (.success
        ⟨bound,JSONShift.validated.mp valid,_,_,JSONParsed.produced.mp datum⟩
        (JSONRawAllocate.built.mp heap))
  · intro h
    cases h with
    | abrupt bad => exact .abrupt (converted.mpr bad)
    | parse read built =>
      cases built with
      | bad bad =>
        exact .invalid (converted.mpr read)
          (bad.imp_right fun no yes => no (JSONShift.validated.mp yes))
      | success ok heap =>
        obtain ⟨edge,valid,_,_,datum⟩ := ok
        exact .made (converted.mpr read) edge (JSONShift.validated.mpr valid)
          (JSONParsed.produced.mpr datum) (JSONRawAllocate.built.mpr heap)

end JsProof.JSCert.Registered.JSONRawCall
