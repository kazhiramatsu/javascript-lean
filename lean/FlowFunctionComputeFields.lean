import FlowFunctionComputeInvoke

/-!
Construct the function object before reading its fresh own name.
Both record calls allocate the argument object and use ordinary [[Get]]
for the left and right fields, with the separator added between reads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionComputeComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap)
open Values (Number Text)
open GeneratorMeta (V num key str flag)
open FunctionReturn (Frame enter)
open FunctionResolution (string)
open FunctionResolutionComposition (CasePlan view view_iff after next peeking accessing fetching seeing some_bind)
open FunctionCompute (Agrees)
open FunctionCompute.Recursive (Form Closure Answer point smaller finish prepare exactAt target)
variable {A B S W : Type} {p : FunctionCompute.Program} {strict : Bool} {form : Form}

open FunctionCompute.Fields (Input obj)
open FunctionNewComposition (ordinary ordinary_eq)
open EvalBaseComposition (fresh fresh_eq)

def tag (name : String) (arity : Nat) : Code S V :=
  (isolate FunctionNew.start (ordinary name arity)).bind fun r =>
    fetch (r.2.node r.1) fun f =>
      fetch (f.own (key "name")) fun
      | .data (.primitive (.text _)) .. => .done (str "function")
      | _ => .blocked "ordinary name missing"

theorem tag_eq (name arity) (s : S) :
    effect (tag name arity) s = (FunctionCompute.tag name arity).map fun v => (v,s) := rfl

def measured (arity : Nat) (x : Code S V) : Code S (List V) :=
  (tag "__func" arity).bind fun k => x.bind fun v => .done [k,v]

theorem collect (x : Code S A) (f : A → B) (s : S) :
    view (x.bind fun a => .done (f a)) s = (view x s).map f := by
  rw [after,view]; cases effect x s <;> rfl

theorem measured_eq (arity) (x : Code S V) (s : S) :
    view (measured arity x) s = FunctionCompute.measured arity (view x s) := by
  rw [measured,peeking (tag_eq ..),FunctionCompute.measured]
  apply continue_eq; intro k
  rw [collect x (fun v => [k,v])]
  cases view x s <;> rfl

def field (v : V) (name : String) : Code (Heap Unit) V :=
  match v with
  | .object i => FunctionNewComposition.read FunctionNew.deny i (key name) 2
  | _ => .blocked "object required"

theorem field_eq (v name h) : effect (field v name) h =
    (FunctionCompute.Fields.read h v name).map fun x => (x,h) := by
  cases v with
  | object i =>
    rw [field,FunctionNewComposition.read,sequence,AnnexIteration.read_eq,FunctionCompute.Fields.read]
    dsimp only [Objects.get]
    cases Objects.search h i (key name) 2 with
    | none => rfl
    | some t =>
      cases t with
      | none => rfl
      | some o =>
        dsimp only [Option.map]
        cases o.descriptor with
        | data => rfl
        | accessor getter _ _ _ => cases getter <;> rfl
  | _ => rfl

def blank : Heap Unit := ⟨[{}],()⟩

def fields (strict useArg : Bool) (p : Input) : Code (Heap Unit) V :=
  (fresh (obj p)).bind fun i =>
    let f := enter strict (if useArg then ["arg"] else []) [.object i]
    fetch (if useArg then f.get "arg" else some (f.argument 0)) fun v =>
      (field v "name").bind fun x =>
      fetch (ObjectBox.plus x (string p.sep)) fun left =>
      (field v "surname").bind fun y => value (ObjectBox.plus left y)

theorem fields_eq (strict useArg p) :
    view (fields strict useArg p) blank = FunctionCompute.Fields.run strict useArg p := by
  rw [fields,after,fresh_eq,some_bind,FunctionCompute.Fields.run]
  dsimp only
  cases useArg <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    rw [fetching]
    apply continue_eq; intro v
    rw [peeking (field_eq ..)]
    apply continue_eq; intro x
    rw [fetching]
    apply continue_eq; intro left
    rw [peeking (field_eq ..)]
    apply continue_eq;intro y
    exact value_eq ..

def pair (strict : Bool) (a b : Input) : Code (Heap Unit) (List V) :=
  (tag "__func" 0).bind fun x =>
  (localRun blank (fields strict false a)).bind fun u =>
  (tag "func__" 1).bind fun y =>
  (fields strict true b).bind fun v => .done [x,u,y,v]

theorem pair_eq (strict a b) : view (pair strict a b) blank = FunctionCompute.invokeBoth strict a b := by
  rw [pair,FunctionCompute.invokeBoth,peeking (tag_eq ..)]
  apply continue_eq;intro x
  rw [peeking (local_eq ..),fields_eq]
  apply continue_eq;intro u
  rw [peeking (tag_eq ..)]
  apply continue_eq;intro y
  rw [collect _ (fun v => [x,u,y,v]),fields_eq]
  cases FunctionCompute.Fields.run strict true b <;> rfl

end JsProof.Test262.FunctionComputeComposition
