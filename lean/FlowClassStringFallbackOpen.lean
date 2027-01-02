import FlowClassStringCompareHandler
import FlowClassStringOrderMethods
import Test262StringCaseFallback
import Test262StringLocaleFallback

/-! An object receiver without @@toPrimitive tries toString first.
    Run its fresh-object method and expose the extended heap for
    the subsequent valueOf lookup on the same receiver. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCaseFallback.FallbackFlow
open Objects
open Values (Datum Text Number)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World State getter proto lookup)
open StringScripts.StringFlow (Code OutcomeCode V get get_effect)
open StringUnitLoop (Measured Iterations Checked)
open StringCaseLegacy.CaseFlow (target domain)
open StringMethodLoan.LoanFlow (resolve resolve_iff borrow borrow_iff)
open StringSplitOrder (Methods Body ops find invoke)
open StringSplitOrder.OrderFlow (body body_effect source source_iff)
open StringFallbackOrder (Fallback)
open Strings.Entrance (Failure)
variable {i : ObjectId} {ms : Methods} {h t : World}

def readValue (i : ObjectId) (k : Key) : Code V :=
  (get i k).bind fun
    | .normal v => .done v
    | _ => .blocked "abrupt conversion property lookup"

theorem read_iff {k v} :
    Runs machine (readValue i k) h v t ↔ StringScripts.lookup h i k = some (.normal v,t) := by
  rw [readValue,Flow.Linear.joined]
  constructor
  · rintro ⟨(_|_|_),_,first,last⟩ <;> cases last
    rw [get_effect] at first
    exact first
  intro ok
  exact ⟨_,_,(get_effect ..).trans ok,.done⟩

def freshBody : Option Body → Bool
  | some .fresh => true
  | _ => false

theorem fresh_iff {b} : freshBody b = true ↔ b = some .fresh := by
  cases b with
  | none => exact ⟨fun eq => False.elim (Bool.noConfusion eq),fun eq => by cases eq⟩
  | some b => cases b <;> constructor <;> intro eq <;> cases eq <;> rfl

def first (ms : Methods) (i : ObjectId) : Code Unit :=
  (readValue i StringScripts.primitiveKey).bind fun exotic =>
  (expectTrue (decide (exotic = .undef))).bind fun _ =>
  (readValue i Conversion.toStringKey).bind fun f =>
  if freshBody (find ms f) then (body .fresh).bind fun _ => .done ()
  else .blocked "expected an object-returning toString"

theorem first_iff : Runs machine (first ms i) h () t ↔
    ∃ u f z, StringScripts.lookup h i StringScripts.primitiveKey = some (.normal .undef,u) ∧
      StringScripts.lookup u i Conversion.toStringKey = some (.normal f,z) ∧ find ms f = some .fresh ∧
      t = (z.allocate (proto 0)).2 := by
  rw [first,Runs.bind_iff]
  constructor
  · rintro ⟨_,u,exotic,rest⟩
    obtain ⟨_,_,missing,more⟩ := Runs.bind_iff.mp rest
    obtain ⟨absent,rfl⟩ := (Confirms.test ..).run.mp missing
    obtain ⟨f,z,resolved,run⟩ := Runs.bind_iff.mp more
    rw [of_decide_eq_true absent] at exotic
    by_cases fresh : freshBody (find ms f) = true
    · rw [ite_eq_left fresh,Flow.Linear.joined] at run
      obtain ⟨_,_,allocated,done⟩ := run
      rw [body_effect] at allocated
      cases allocated
      cases done
      exact ⟨_,f,z,read_iff.mp exotic,read_iff.mp resolved,fresh_iff.mp fresh,rfl⟩
    rw [ite_eq_right fresh] at run
    cases run
  rintro ⟨u,f,z,exotic,resolved,fresh,rfl⟩
  refine ⟨_,_,read_iff.mpr exotic,.bind ((Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩)
    (.bind (read_iff.mpr resolved) ?_)⟩
  rw [ite_eq_left (fresh_iff.mpr fresh)]
  exact .bind (Flow.Linear.runs_iff.mpr (body_effect .fresh z)) .done

end JsProof.Test262.StringCaseFallback.FallbackFlow
