import FlowFunctionResolutionCase

/-!
The reverse declaration search has a position witness. Only the selected
body allocates. Instantiating later var declarations retains that identity.
Resolution and the subsequent call consult the current heap and registry.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionResolutionComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Key)
open Values (Text)
open GeneratorMeta (V num key str flag)
open FunctionReturn (World State Frame Env enter bodyAt)
open FunctionNew (Form base)
open FunctionResolution (Mode string)
open VariableGlobal (Reference value global)
open VariableHoist (populate)
variable {A B S : Type} {g t : Object} {h u : World} {i j : ObjectId} {x y : V}
  {strict : Bool} {p : FunctionResolution.Program}

open FunctionReturnComposition (declare declare_eq invoke invoke_eq)
open FunctionResolution.Last (select NoName)
open EvalObject (put put_eq)

def pick (name : String) : List (String × A) → Code S (Option A)
  | [] => .done none
  | (x,d)::tail => (pick name tail).bind fun
    | some v => .done (some v)
    | none => .done (if name = x then some d else none)

theorem pick_eq (name) (ds : List (String × A)) (s : S) :
    effect (pick name ds) s = some (select name ds,s) := by
  induction ds with
  | nil => rfl
  | cons hd tail ih =>
    obtain ⟨x,d⟩ := hd
    rw [pick,sequence,ih,select]
    cases select name tail <;> rfl

theorem latest {name} {ds : List (String × A)} {v : A} {s : S} :
    Trace (pick name ds) s (some v) s ↔
      ∃ before rest, ds = before ++ (name,v)::rest ∧ NoName name rest := by
  rw [Trace,trace_iff,pick_eq,Option.some.injEq,Prod.mk.injEq,← FunctionResolution.Last.latest]
  exact ⟨And.left,fun h => ⟨h,rfl⟩⟩

def declareVars (name : String) (i : ObjectId) (vars : List Key) : Code World Unit :=
  (isolate (VariableGlobal.store name (.object i)) (fill false vars)).bind fun result =>
    .read fun h => .write {h with extra := {h.extra with globals := result.2}} (.done ())

theorem declareVars_eq (name i vars h) : store (declareVars name i vars) h =
    some {h with extra := {h.extra with globals := populate false (VariableGlobal.store name (.object i)) vars}} := by
  rw [declareVars,store_bind,isolate_eq,store_effect,fill_eq];rfl

def create (strict : Bool) (name : String) (ds : List (String × V)) (vars : List Key) :
    Code World Unit :=
  (pick name ds).bind fun found => fetch found fun v =>
    (declare name ⟨.constant v,strict,[]⟩).bind fun i => declareVars name i vars

theorem create_eq (strict name ds vars) :
    store (create strict name ds vars) (base {}) = FunctionResolution.Last.create strict name ds vars := by
  rw [create,store_bind,pick_eq,some_bind,store_fetch,FunctionResolution.Last.create]
  apply continue_eq; intro v
  rw [store_bind,declare_eq,some_bind,declareVars_eq];rfl

def resolve (name : String) : Code World ObjectId := .read fun h =>
  fetch (value h.extra.globals (.name name)) fun
  | .object i => .done i
  | _ => .blocked "expected installed function"

theorem resolve_eq (name h) : effect (resolve name) h =
    (FunctionResolution.Last.resolve h name).map (fun v => (v,h)) := by
  rw [resolve,effect,FunctionResolution.Last.resolve]
  cases value h.extra.globals (.name name) with
  | none => rfl
  | some v => cases v <;> rfl

def call (name : String) : Code World V :=
  (resolve name).bind fun i => invoke i []

theorem call_eq (name h) : effect (call name) h =
    (FunctionResolution.Last.call h name).map (fun v => (v,h)) := by
  rw [call,accessing (resolve_eq ..),FunctionResolution.Last.call]
  cases FunctionResolution.Last.resolve h name with
  | none => rfl
  | some i => exact invoke_eq ..

theorem survives {name v ds} (picked : select name ds = some v) (strict vars) :
    ∃ h, Trace (create strict name ds vars) (base {}) () h ∧ h.nodes.length = 6 ∧
      h.extra.globals.own (key name) = some (.data (.object 5) true true false) ∧
      Trace (resolve name) h 5 h ∧ Trace (call name) h v h := by
  obtain ⟨h,made,len,prop,id,called⟩ := FunctionResolution.Last.survives picked strict vars
  refine ⟨h,store_trace.mpr ((create_eq ..).trans made),len,prop,?_,?_⟩
  · rw [Trace,trace_iff,resolve_eq,id];rfl
  · rw [Trace,trace_iff,call_eq,called];rfl

def assign (name : String) (x : V) : Code World Unit := .read fun h =>
  (isolate h.extra.globals (put (key name) x)).bind fun r =>
    .write {h with extra := {h.extra with globals := r.2}} (.done ())

theorem assign_eq (name x h) :
    store (assign name x) h = FunctionResolution.assign h name x := by
  rw [assign,store_read,store_bind,isolate_eq,store_effect,put_eq,FunctionResolution.assign]
  cases LexicalDynamic.put h.extra.globals (key name) x <;> rfl

def defined (name : String) : Code World V :=
  (resolve name).bind fun i => .read fun h =>
    fetch (bodyAt i h.extra.functions) fun _ => .done (str "function")

theorem defined_eq (name h) : effect (defined name) h =
    (FunctionResolution.defined h name).map (fun v => (v,h)) := by
  rw [defined,accessing (resolve_eq ..),FunctionResolution.defined]
  cases FunctionResolution.Last.resolve h name with
  | none => rfl
  | some i =>
    rw [some_bind,some_bind,effect]
    cases bodyAt i h.extra.functions <;> rfl

end JsProof.Test262.FunctionResolutionComposition
