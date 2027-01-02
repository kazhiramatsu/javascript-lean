import JModelAsiLines
import FlowSeries
import FlowLaws

/-!
Run the entire declaration pass before any statement. Only function
declarations install closures. Each declaration uses the heap produced
by the previous one, including names shared by both halves of a file.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.AsiCall
open Test262 Test262.Asi.Call
open GeneratorMeta (V num key)
open Flow (Plan)
variable {s t : Memory} {p : Script}

def install : Line → Task Unit
  | .define x f =>
    match f with
    | .lambda .. =>
      (ask f []).bind fun v => .read fun u => .write (Asi.Call.put u x v) (.done ())
    | _ => .blocked "expected function declaration"
  | _ => .done ()

theorem installed {l : Line} :
    Flow.Runs machine (install l) s () t ↔ hoist s l = some t := by
  cases l with
  | define x f =>
    cases f with
    | lambda self formal store result end_ dead =>
      let pair := allocate s [] self formal store result
      have ok : Flow.Runs machine (install (.define x
          (.lambda self formal store result end_ dead))) s () (Asi.Call.put pair.2 x pair.1) :=
        Flow.Runs.bind_iff.mpr ⟨pair.1,pair.2,evaluated.mpr ⟨1,rfl⟩,.read (.write .done)⟩
      change _ ↔ some (Asi.Call.put pair.2 x pair.1) = some t
      rw [Option.some.injEq]
      constructor
      · exact fun run => (Flow.Runs.deterministic ok run).2
      · intro eq
        exact eq ▸ ok
    | _ =>
      constructor
      · intro bad
        cases bad
      · intro bad
        cases bad
  | _ =>
    change Flow.Runs machine (.done ()) s () t ↔ some s = some t
    rw [Flow.Runs.done_iff,Option.some.injEq,and_iff_right rfl]

def globals (p : Script) :=
  (p.flatMap names).foldl (fun s x => Asi.Call.put s x .undef) ({} : Memory)

def prepare (p : Script) : Task Unit :=
  .write (globals p) (Flow.Series.compile install p)

theorem prepared :
    Flow.Runs machine (prepare p) s () t ↔ init p = some t := by
  rw [prepare,Flow.Runs.write_iff]
  exact Flow.Series.execute installed

end JsProof.JSCert.Registered.AsiCall
