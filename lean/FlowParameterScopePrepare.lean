import FlowParameterScopeDispatch
import FlowParameterScopeInspect

/-!
The outer declarations start with their undefined values. A formal
cell exists before an initializer executes. The subsequent variable
frame is distinct, even when its local name repeats the formal.
A suspended generator already owns both environments.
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

def base (p : ParameterScope.Program) : Code Store Unit :=
  let probes := p.probes.map (fun x => (x,some (Cell.value .undef)))
  .write {global := probes} <|
    (put .global p.outer (some (.value (p.before.getD .undef)))).bind fun _ =>
    put .parameter p.formal none

theorem base_eq (p : ParameterScope.Program) (s : Store) :
    store (base p) s = some p.base := rfl

def firstValue (v : Datum) (init : Initial) : Code Store Cell :=
  if v = .undef then
    match init with
    | .literal x => .done (.value x)
    | .probe cap => (save cap parameters).bind fun _ => .done (cap.cell parameters)
  else .done (.value v)

theorem firstValue_eq (v : Datum) (init : Initial) (s : Store) :
    effect (firstValue v init) s = init.eval s v := by
  unfold firstValue Initial.eval
  by_cases h : v = .undef
  · rw [ite_eq_left h,ite_eq_left h]
    cases init with
    | literal => rfl
    | probe cap => rw [resume,save_eq]; rfl
  · rw [ite_eq_right h,ite_eq_right h]; rfl

theorem firstValue_iff {init : Initial} {cell : Cell} :
    Trace (firstValue v init) s cell t ↔ Evaluated s v init cell t := by
  rw [Trace,trace_iff,firstValue_eq]
  refine ⟨ParameterScope.evaluated,?_⟩
  intro h
  cases h with
  | supplied neq => unfold Initial.eval; rw [ite_eq_right neq]; rfl
  | literal => rw [Initial.eval,ite_eq_left rfl]; rfl
  | probe saved =>
    rw [Initial.eval,ite_eq_left rfl]
    rw [saved]; rfl

def enter (p : ParameterScope.Program) (value : Cell) : Code Store Unit :=
  (put .parameter p.formal (some value)).bind fun _ =>
    put .variable p.localName
      (some (if p.localName = p.formal then value else .value .undef))

theorem enter_eq (p : ParameterScope.Program) (value : Cell) (s : Store) :
    store (enter p value) s = some (p.enter s value) := rfl

def prepare (p : ParameterScope.Program) : Code Store Unit :=
  (dispatch p.target p.supplied).bind fun ticket =>
    fetch ticket.input fun v =>
      (base p).bind fun _ =>
      (firstValue v p.initial).bind (enter p)

theorem prepare_eq (p : ParameterScope.Program) (s : Store) :
    store (prepare p) s = p.prepare := by
  rw [prepare,store_bind,dispatch_eq,ParameterScope.Program.prepare]
  cases p.target.ticket p.supplied with
  | none => rfl
  | some ticket =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [store_fetch]
    cases ticket.input with
    | none => rfl
    | some v =>
      dsimp only [Bind.bind,Option.bind]
      rw [store_prefix (base_eq ..),store_bind,firstValue_eq]
      cases p.initial.eval p.base v with
      | none => rfl
      | some pair => cases pair; rfl

theorem prepare_iff : Trace (prepare p) s () t ↔ Prepared p t := by
  rw [Trace,store_trace,prepare_eq]
  refine ⟨ParameterScope.prepared,?_⟩
  rintro ⟨ticket,bound,after,called,arg,initial,rfl⟩
  have issued := (on_store (dispatch_eq p.target p.supplied s)).mp
    (dispatch_iff.mpr ⟨called,rfl⟩)
  have boundAt := trace_iff.mp (firstValue_iff.mpr initial)
  rw [firstValue_eq] at boundAt
  rw [ParameterScope.Program.prepare,issued.1]
  dsimp only [Bind.bind,Option.bind]
  rw [arg]; dsimp only; rw [boundAt]; rfl

def deliver (status : Status) (resume : Bool) : Code Store Unit :=
  match status,resume with
  | .entered,false | .suspended,true => .done ()
  | _,_ => .blocked "entry/resumption mismatch"

theorem deliver_eq (status : Status) (resume : Bool) (s : Store) :
    store (deliver status resume) s = ParameterScope.deliver status resume s := by
  cases status <;> cases resume <;> rfl

theorem waiting (deferred : target.deferred = true) (s : Store) :
    store (deliver target.status false) s = none ∧ Trace (deliver target.status true) s () s := by
  rw [deliver_eq,Trace,store_trace,deliver_eq]; exact ParameterScope.waiting deferred s

end JsProof.Test262.ParameterScopeComposition
