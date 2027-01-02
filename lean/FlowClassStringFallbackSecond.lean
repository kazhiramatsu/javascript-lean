import FlowClassStringFallbackOpen

/-! A call that returns another object has exhausted the alternatives.
    A thrown value is propagated on the heap left by the method. -/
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

abbrev Exit := Objects.Completion V

def finishValue : Exit → Exit
  | .normal (.object _) | .typeError => .typeError
  | .normal v => .normal v
  | .throwValue e => .throwValue e

theorem finish_eq (out : Outcome State V) :
    Conversion.finish (out.map Conversion.candidate) = (finishValue out.1,out.2) := by
  obtain ⟨r,w⟩ := out
  cases r with
  | normal v => cases v <;> rfl
  | _ => rfl

def second (ms : Methods) (i : ObjectId) : OutcomeCode V :=
  (readValue i Conversion.valueOfKey).bind fun g =>
  fetch (find ms g) fun b =>
    (body b).bind fun out => .done (finishValue out)

theorem second_iff {r} :
    Runs machine (second ms i) h r t ↔
    ∃ g v b, StringScripts.lookup h i Conversion.valueOfKey = some (.normal g,v) ∧
      find ms g = some b ∧
      (r,t) = Conversion.finish ((StringSplitOrder.invoke v b).map Conversion.candidate) := by
  rw [second,Runs.bind_iff]
  constructor
  · rintro ⟨g,v,got,run⟩
    cases found : find ms g with
    | none => rw [found] at run; cases run
    | some b =>
      rw [found,fetch,Flow.Linear.joined] at run
      obtain ⟨a,z,invoked,done⟩ := run
      rw [body_effect] at invoked
      cases done
      refine ⟨g,v,b,read_iff.mp got,found,?_⟩
      rw [finish_eq,Option.some.inj invoked]
  rintro ⟨g,v,b,got,found,eq⟩
  refine ⟨g,v,read_iff.mpr got,?_⟩
  rw [found,fetch]
  rw [finish_eq] at eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact .bind (Flow.Linear.runs_iff.mpr (body_effect b v)) .done

def convert (ms : Methods) (i : ObjectId) : OutcomeCode V :=
  (first ms i).bind fun _ => second ms i

theorem convert_iff {r} : Runs machine (convert ms i) h r t ↔ Fallback ms h i (r,t) := by
  rw [convert,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,init,last⟩
    obtain ⟨u,f,z,absent,read,fresh,rfl⟩ := first_iff.mp init
    obtain ⟨g,v,b,got,found,done⟩ := second_iff.mp last
    exact ⟨u,f,z,g,v,b,absent,read,fresh,z.allocate_fresh (proto 0),z.node_allocate (proto 0),
      got,found,done⟩
  rintro ⟨u,f,z,g,v,b,absent,read,fresh,_,_,got,found,done⟩
  exact ⟨_,_,first_iff.mpr ⟨u,f,z,absent,read,fresh,rfl⟩,
    second_iff.mpr ⟨g,v,b,got,found,done⟩⟩

end JsProof.Test262.StringCaseFallback.FallbackFlow
