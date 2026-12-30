import Test262PromiseDictionaryPendingOrder
import Test262PromiseDictionaryCheck

/-!
The checker uses the fulfillment or rejection branch selected by the native reaction. Rejections must match the originally allocated Test262Error by identity. Fulfillment checks see the actual order and values of the null-prototype aggregate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryPending
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionary (Expect)
open PromiseDictionaryNative (Input Observer Guaranteed)
open PromiseDictionary.Check (Context passes Checked checked)
def Report.compare : Report → Bool
  | .rejected _ => false
  | .returned _ => true

def Work.env : Work → GeneratorMeta.Env
  | .many false .. => []
  | _ => [("error",.object PromiseDictionary.Inputs.error)]

def expected (h : Store) : Expect → Async.Value
  | .saved => saved
  | .fresh => .object (h.allocate PromiseDictionary.Inputs.plain).1
  | .absent => .scalar .undef

def ctx (p : Program) (h : Store) (id : ObjectId) : Context := ⟨h,p.work.env,id,true⟩

def watch (p : Program) : Observer := fun h r =>
  match p.report,r with
  | .rejected wanted,.rejected actual => actual.same (expected h wanted)
  | .returned tests,.fulfilled (.object id) => passes (ctx p h id) none tests
  | _,_ => false

def Observed (p : Program) (h : Store) (r : Async.Outcome) : Prop :=
  match p.report,r with
  | .rejected wanted,.rejected actual => actual = expected h wanted
  | .returned tests,.fulfilled (.object id) => Checked (ctx p h id) none tests
  | _,_ => False

theorem observed {p : Program} {h : Store} {r : Async.Outcome}
    (ok : watch p h r = true) : Observed p h r := by
  unfold Observed
  cases report : p.report with
  | rejected x =>
    cases r with
    | rejected actual =>
      simp only [watch,report] at ok
      exact (Async.Value.same_iff _ _).mp ok
    | fulfilled _ => simp only [watch,report] at ok; cases ok
  | returned tests =>
    cases r with
    | rejected _ => simp only [watch,report] at ok; cases ok
    | fulfilled actual =>
      cases actual <;> simp only [watch,report] at ok <;> try cases ok
      exact checked ok

def verify (compare : Bool) (p : Program) : Bool :=
  decide (compare = p.report.compare) &&
    (prepare p.work).any (fun x => PromiseDictionaryNative.verify p.op x true (watch p))

def Passed (compare : Bool) (p : Program) : Prop :=
  compare = p.report.compare ∧
  ∃ x, prepare p.work = some x ∧ PromiseDictionaryNative.Passed p.op x true (watch p) ∧
    ∃ (t : PromiseDictionaryNative.Machine) (r : Async.Outcome),
      Guaranteed t.log ∧ t.jobs.queue = [] ∧ t.jobs.unhandled = [] ∧
      t.checks = [r] ∧ Observed p t.log.active.heap r ∧
      t.reports = [PromiseDictionaryNative.success]

theorem verified {helpers : Bool} {p : Program} (ok : verify helpers p = true) : Passed helpers p := by
  rw [verify,Bool.and_eq_true] at ok
  obtain ⟨profile,done⟩ := ok
  cases source : prepare p.work with
  | none => rw [source] at done; cases done
  | some x =>
    rw [source,Option.any_some] at done
    have executed := PromiseDictionaryNative.verified done
    obtain ⟨t,r,state,idle,handled,record,same,reports⟩ := PromiseDictionaryNative.observed executed
    exact ⟨of_decide_eq_true profile,x,source,executed,t,r,state,idle,handled,record,observed same,reports⟩
end JsProof.Test262.PromiseDictionaryPending
