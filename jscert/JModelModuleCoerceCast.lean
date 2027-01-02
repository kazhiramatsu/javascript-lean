import FlowClassToPrimitiveExotic
import FlowLinearIsolate
import Test262DynamicCoerce

/-!
Run the real @@toPrimitive lookup and OrdinaryToPrimitive method order.
The three-event direct trace and four-event fallback trace determine
which callable is present, independently of primitive result equality.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.CoerceCast
open Test262 Test262.DynamicCoerce
open Objects.Conversion (Hint)
open Values (Datum)
open Flow (Runs)
open Flow.Linear (machine effect isolate fetch)
variable {W : Type} {v : View} {hint : Hint} {d : Datum} {log : Trace} {e : Expected}

def primitive (v : View) (hint : Hint) : Flow.Linear.Code Heap (Objects.Completion Objects.Value) :=
  Flow.Coercion.run (Flow.Coercion.methods (ops v)) 0 (some hint) (.object 0)

theorem primitive_eq :
    effect (primitive v hint) (heap []) = full v hint := by
  have known := observed v hint
  rw [known]
  generalize expected v hint = out at known ⊢
  obtain ⟨a,h⟩ := out
  exact Flow.Linear.runs_iff.mp
    ((Flow.Coercion.run_iff (Flow.Coercion.models machine (ops v)) 0 (some hint) (.object 0)).mpr
      known)

def convert (v : View) (hint : Hint) : Flow.Linear.Code W (Datum × Trace) :=
  (isolate (heap []) (primitive v hint)).bind fun
  | (.normal (.primitive d),h) =>
    fetch (finish hint d) fun out => .done (out,h.extra)
  | _ => .blocked "conversion did not return a primitive"

theorem convert_eq (w : W) :
    effect (convert v hint) w = (DynamicCoerce.cast v hint).map (fun a => (a,w)) := by
  rw [convert,Flow.Linear.sequence,Flow.Linear.isolate_eq,primitive_eq,DynamicCoerce.cast]
  cases full v hint with
  | none => rfl
  | some pair =>
    obtain ⟨result,h⟩ := pair
    cases result with
    | normal x =>
      cases x with
      | primitive p =>
        dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
        cases finish hint p <;> rfl
      | _ => rfl
    | _ => rfl

theorem convert_iff {w z : W} :
    Runs machine (convert v hint) w (d,log) z ↔
      DynamicCoerce.cast v hint = some (d,log) ∧ w = z := by
  rw [Flow.Linear.runs_iff,convert_eq]
  cases DynamicCoerce.cast v hint with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h.1⟩
  | some pair => exact ⟨fun eq => by cases eq; exact ⟨rfl,rfl⟩,
      fun ⟨eq,same⟩ => by cases eq; cases same; rfl⟩

theorem from_method {s : Slot} {direct : Bool}
    (obtained : full v hint = some (.normal (.primitive s.result),heap (trace hint direct)))
    (ran : DynamicCoerce.cast v hint = some (d,log)) :
    finish hint s.result = some d ∧ trace hint direct = log := by
  rw [DynamicCoerce.cast,obtained] at ran
  dsimp only [Option.bind_eq_bind,Option.bind_some] at ran
  cases h : finish hint s.result <;> rw [h] at ran
  · cases ran
  · cases ran; exact ⟨rfl,rfl⟩

theorem separate (hint : Hint) : trace hint true ≠ trace hint false := by
  intro eq
  have lengths : (3 : Nat) = 4 := congrArg List.length eq
  cases lengths

def Checks (v : View) (hint : Hint) (e : Expected) :=
  Runs machine (convert v hint) () (e.preferred,trace hint true) () ∧
    Runs machine (convert v (other hint)) () (e.alternate,trace (other hint) false) ()

theorem checks_iff : Checks v hint e ↔ Observed v hint e := by
  rw [Checks,convert_iff,convert_iff,and_iff_left rfl,and_iff_left rfl]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨a,b,?_⟩
    cases one : v.slot hint with
    | none =>
      cases two : v.slot (other hint) with
      | none =>
        rw [DynamicCoerce.cast,absent one two] at a
        cases a
      | some => exact (separate hint (from_method (fallback one two) a).2.symm).elim
    | some s =>
      cases two : v.slot (other hint) with
      | none =>
        have same : v.slot (other (other hint)) = some s := by rw [swapped,one]
        exact ⟨s,rfl,rfl,(from_method (first one) a).1,(from_method (fallback two same) b).1⟩
      | some => exact (separate _ (from_method (first two) b).2).elim
  · intro h; exact ⟨h.direct,h.secondary⟩

end JsProof.JSCert.Registered.CoerceCast
