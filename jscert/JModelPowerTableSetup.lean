import Test262OperatorTables
import FlowLinearGuard
import FlowSeries

/-!
Materialize every setup action in order. Table writes retain existing
numeric entries and update the length even for a nonconsecutive index.
Fresh named bindings are checked in the current environment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.PowerTable
open Test262 Test262.OperatorTable
open Values (Number)
open Flow.Linear (machine Code fetch require require_iff)
variable {s t : Store} {c d : Counters} {a : Setup} {q : Trial}
  {ls : List OperatorTable.Loop} {p : OperatorTable.Program} {strict : Bool} {src : String}

def prepare : Setup → Code Store Unit
  | .scalar x n => .read fun s =>
    require (fresh s x) (.write ((x,.scalar n)::s) (.done ()))
  | .array x => .read fun s =>
    require (fresh s x) (.write ((x,.array {})::s) (.done ()))
  | .write x i n => .read fun s => require (i < 64) <|
    fetch (array s x) fun table => .write ((x,.array (table.write i n))::s) (.done ())

theorem initialize_iff : Flow.Runs machine (prepare a) s () t ↔ step s a = some t := by
  rw [Flow.Linear.store_iff]
  cases a with
  | scalar x n | array x =>
    rw [prepare,Flow.Linear.store_read,require,step]
    cases fresh s x <;> rfl
  | write x i n =>
    rw [prepare,Flow.Linear.store_read,Flow.Linear.store_require,step]
    cases (guard (i < 64) : Option Unit) with
    | none => rfl
    | some v =>
      simp only [Option.bind_eq_bind,Option.bind_some]
      rw [Flow.Linear.store_fetch]
      rfl

theorem written_entry {x : String} {i : Nat} {n : Number}
    (ok : Flow.Runs machine (prepare (.write x i n)) s () t) :
    ∃ old next, i < 64 ∧ array s x = some old ∧ array t x = some next ∧
      next.read i = some n ∧ next.length = max old.length (i+1) ∧
      ∀ j, j < old.length → j ≠ i → next.read j = old.read j := by
  have done := initialize_iff.mp ok
  rw [step] at done
  by_cases small : i < 64
  · rw [guard,ite_eq_left small] at done
    cases read : array s x with
    | none => rw [read] at done; cases done
    | some old =>
      rw [read] at done
      cases done
      refine ⟨old,old.write i n,small,rfl,?_,written ..,rfl,fun _ lt ne => preserves _ n lt ne⟩
      rw [array,OperatorTable.find,ite_eq_left rfl]
      rfl
  · rw [guard,ite_eq_right small] at done
    cases done

theorem initialized {xs : List Setup} :
    Flow.Runs machine (Flow.Series.compile prepare xs) s () t ↔ Initialized xs s t := by
  constructor
  · induction xs generalizing s with
    | nil => intro h; cases Flow.Series.empty.mp h; exact .done
    | cons a xs ih =>
      intro h
      obtain ⟨_,one,more⟩ := Flow.Series.cons.mp h
      exact .next (initialize_iff.mp one) (ih more)
  · intro h
    induction h with
    | done => exact .done
    | next one _ more => exact Flow.Series.cons.mpr ⟨_,initialize_iff.mpr one,more⟩

end JsProof.JSCert.Registered.PowerTable
