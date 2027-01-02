import Test262DynamicArgumentAbrupt
import FlowDynamicOptionBoundary
import FlowLinearComponent

/-!
An abrupt specifier never reaches NewPromiseCapability. The successful
alternative uses the ordinary dynamic-option plan, projected onto the
host store so it cannot modify the heap that evaluated the argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AbruptBoundary
open Test262 Test262.DynamicArgumentAbrupt
open DynamicOption (Specifier)
open DynamicOption.Interrupt (Exit Store)
open Flow (Runs)
open Flow.Linear (machine effect fetch)
abbrev Code := Flow.Linear.Code (Store × Heap)

def host : Flow.Linear.Projection Store (Store × Heap) :=
  Flow.Linear.projection Prod.fst (fun w t => (t,w.2))
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def proceed : Except Exit Specifier → Code DynamicOption.Interrupt.Result
  | .error x => .done (.abrupt x)
  | .ok value => host.lift id (DynamicOptionComposition.continueWith value (.ok .omitted))

theorem proceed_eq (v : Except Exit Specifier) (s : Store) (h : Heap) :
    effect (proceed v) (s,h) = (resume s v).map (fun r => (r.1,r.2,h)) := by
  cases v with
  | error => rfl
  | ok value =>
    rw [proceed,Flow.Linear.lift_eq,DynamicOptionComposition.continue_eq]
    rfl

theorem stopped (x : Exit) (s : Store) (h : Heap) :
    Runs machine (proceed (.error x)) (s,h) (.abrupt x) (s,h) :=
  Flow.Linear.runs_iff.mpr rfl

theorem forwarded (name : Values.Text) (s : Store) (h : Heap) :
    Runs machine (proceed (.ok (.text name))) (s,h) (.normal (.request name []))
      ({s with fresh := s.fresh+1, calls := s.calls ++ [(name,[])]},h) := by
  rw [Flow.Linear.runs_iff,proceed_eq,regular]
  rfl

def toGetter (p : Subject) (env : Runtime.State) : Code DynamicOption.Interrupt.Result :=
  .read fun (_,h) =>
    match Runtime.get env p.binding with
    | .ok .opaqueObject =>
      fetch (Objects.get (calls p.message) h 0 (getterKey p) (.object 0) 1) fun (v,t) =>
        .read fun (s,_) => .write (s,t) (fetch (asValue v) proceed)
    | _ => .blocked "missing getter base"

theorem getter_eq (p : Subject) (env : Runtime.State) (s : Store) :
    effect (toGetter p env) (s,realm p) = first p env s := by
  rw [toGetter,effect,first]
  dsimp only
  rw [Objects.get_iff.mp (propertyRead p)]
  cases Runtime.get env p.binding with
  | error => rfl
  | ok v => cases v <;> rfl

def toReference (p : Subject) (env : Runtime.State) : Code DynamicOption.Interrupt.Result :=
  .read fun (s,h) =>
    match Runtime.resolve env p.missing with
    | .unresolvable =>
      match Runtime.get env p.missing with
      | .error .reference =>
        let (id,t) := h.allocate referenceError
        .write (s,t) (proceed (.error (.error (.object id))))
      | _ => .blocked "reference lookup did not throw"
    | _ => .blocked "name unexpectedly bound"

theorem reference_eq (p : Subject) (env : Runtime.State) (s : Store) (h : Heap) :
    effect (toReference p env) (s,h) = second p env s h := by
  rw [toReference,effect,second]
  cases Runtime.resolve env p.missing with
  | unresolvable =>
    cases Runtime.get env p.missing with
    | error e => cases e <;> rfl
    | ok => rfl
  | _ => rfl

end JsProof.JSCert.Registered.AbruptBoundary
