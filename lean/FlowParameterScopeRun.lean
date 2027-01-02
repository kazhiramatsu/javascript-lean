import FlowParameterScopePrepare

/-!
Record each boundary of a single activation. These are snapshots of
the actual states in order. Captures and later writes cannot supply
alternative stores to the continuation. Every Executed report can be
reconstructed by the same plan.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ParameterScopeComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ParameterScope (Store Cell Region Closure Chain globals parameters variables)
open Values (Datum)
variable {s t : Store} {name : String} {env : Chain} {r : Region} {v : Datum}
open ParameterScope (Target Member Ticket Ledger arguments heap host key collect Dispatch)
variable {target : Target} {arg : Option Datum} {ticket : Ticket}
open ParameterScope (Initial Evaluated Prepared Status)
variable {p : ParameterScope.Program}
open ParameterScope (Report Executed Check writeLater)
variable {out : Report}

def later (chain : Chain) (x : String) : Option Datum → Code Store Unit
  | none => .done ()
  | some val => assign x chain (.value val)

theorem later_eq (chain : Chain) (x : String) (value : Option Datum) (s : Store) :
    store (later chain x value) s = writeLater s chain x value := by
  cases value with
  | none => rfl
  | some => exact assign_eq ..

def remember {A : Type} (x : Code Store Unit) (k : Store → Code Store A) : Code Store A :=
  x.bind fun _ => .read k

theorem remember_eq {A : Type} (x : Code Store Unit) (k : Store → Code Store A) (s : Store) :
    effect (remember x k) s = (store x s >>= fun t => effect (k t) t) := by
  rw [remember,resume]
  apply continue_eq; intro t; rfl

theorem remember_iff {A : Type} {x : Code Store Unit} {k : Store → Code Store A} {a : A} :
    Trace (remember x k) s a t ↔ ∃ u, Trace x s () u ∧ Trace (k u) u a t := by
  rw [remember,then_iff]
  exact exists_congr fun _ => and_congr Iff.rfl (Flow.VM.execution_iff.trans
    (Flow.Runs.read_iff.trans Flow.VM.execution_iff.symm))

def run (p : ParameterScope.Program) : Code Store Report :=
  remember (prepare p) fun ready =>
  (deliver p.target.status p.resume).bind fun _ =>
  remember (assign p.localName variables (.value p.localValue)) fun assigned =>
  remember (save p.bodyProbe variables) fun saved =>
  remember (later variables p.localName p.later) fun returned =>
  remember (later globals p.outer p.after) fun final =>
  .done ⟨ready,assigned,saved,returned,final⟩

theorem mapped {A B C : Type} {x : Option A} {g : A → Option C}
    {k : A → Option B} {f : B → C} (point : ∀ a, g a = (k a).map f) :
    (x >>= g) = (x >>= k).map f := by
  cases x with
  | none => rfl
  | some a => exact point a

theorem run_eq (p : ParameterScope.Program) (s : Store) :
    effect (run p) s = p.run.map fun report => (report,report.final) := by
  rw [run,ParameterScope.Program.run,remember_eq,prepare_eq]
  apply mapped; intro ready
  rw [resume,deliver_eq]
  apply mapped; intro entry
  rw [remember_eq,assign_eq]
  apply mapped; intro localState
  rw [remember_eq,save_eq]
  apply mapped; intro saved
  rw [remember_eq,later_eq]
  apply mapped; intro returned
  rw [remember_eq,later_eq]
  apply mapped; intro final; rfl

theorem executed_iff : p.run = some out ↔ Executed p out := by
  refine ⟨ParameterScope.executed,?_⟩
  intro ran
  have ready := (prepare_iff (s := {})).mpr ran.setup
  rw [Trace,store_trace,prepare_eq] at ready
  rw [ParameterScope.Program.run,ready]
  rw [Option.bind_eq_bind,Option.bind_some,ran.invoke,Option.bind_some,
      ran.localWrite,Option.bind_some,ran.capture,
      Option.bind_some,ran.localUpdate,Option.bind_some,ran.outerUpdate]
  rfl

theorem run_iff : Trace (run p) s out t ↔ Executed p out ∧ out.final = t := by
  rw [Trace,trace_iff,run_eq,←executed_iff]
  cases p.run with
  | none => exact ⟨(fun h => nomatch h),fun h => nomatch h.1⟩
  | some result =>
    rw [Option.map_some,Option.some.injEq,Prod.mk.injEq,Option.some.injEq]
    constructor <;> rintro ⟨rfl,e⟩ <;> exact ⟨rfl,e⟩

end JsProof.Test262.ParameterScopeComposition
