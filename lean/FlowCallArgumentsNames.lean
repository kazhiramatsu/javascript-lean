import FlowCallArgumentsCell

/-!
The initial global eval binding is configurable. Declaring eval as a
function replaces it with a non-configurable binding and the intrinsic
remains in the heap. A parameter of the same name shadows the global
only during the invocation. The arity follows the formal list.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.CallArgumentsComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Key)
open Objects.Assign (indexKey lengthKey)
open Values (Text)
open GeneratorMeta (V num key str flag)
open FunctionReturn (Frame Env enter)
open FunctionResolution (string)
open FunctionResolutionComposition (CasePlan view view_iff after next peeking accessing fetching seeing some_bind)
open CallArguments (Mode State Store make count readKey readAt start)
variable {A B S : Type} {s t u : State} {h g : Store}
  {strict : Bool} {p : CallArguments.Program}

open CallArguments.Names (Definition name formal realm)
open FunctionNewComposition (ordinary ordinary_eq)
open Objects.Properties (validate install)
abbrev Declarations := Object × Store
abbrev starting : Declarations := (CallArguments.Names.global,realm)

def field (i : ObjectId) : Objects.Properties.Fields :=
  {value := some (.object i),writable := some true,enumerable := some true,configurable := some false}

def define (i : ObjectId) (k : Key) (h : Store) : Code Declarations Unit := .read fun s =>
  fetch (validate s.1.extensible (s.1.own k) (field i)) fun next =>
    .write (install s.1 k next,h) (.done ())

theorem define_eq (i k h s) : store (define i k h) s =
    (Objects.Properties.define s.1 k (field i)).map fun g => (g,h) := by
  rw [define,store_read,store_fetch,Objects.Properties.define]
  cases validate s.1.extensible (s.1.own k) (field i) <;> rfl

def declare (strict : Bool) (d : Definition) : Code Declarations Unit :=
  insist (!strict) (.read fun s =>
    (isolate s.2 (ordinary (name d) (formal d).length)).bind fun r =>
      define r.1 (key (name d)) r.2)

theorem declare_eq (strict d) : store (declare strict d) starting =
    CallArguments.Names.declare strict d := by
  cases strict with
  | true => rfl
  | false =>
    rw [declare,insist,ite_eq_left (show (!false) = true from rfl),store_read,store_bind,isolate_eq,ordinary_eq,
      Option.map_some,some_bind,define_eq]
    let pair := FunctionNew.ordinary realm (name d) (formal d).length
    change (Objects.Properties.define starting.1 (key (name d)) (field pair.1)).map
      (fun g => (g,pair.2)) = (do
        let g ← Objects.Properties.define starting.1 (key (name d)) (field pair.1)
        pure (g,pair.2))
    cases Objects.Properties.define starting.1 (key (name d)) (field pair.1) <;> rfl

theorem replacement :
    starting.1.own (key "eval") = some (.data (.object 4) true false true) ∧
      ∃ t, Trace (declare false .globalEval) starting () t ∧
        t.1.own (key "eval") = some (.data (.object 6) true true false) ∧
        t.2.node 4 = some (GeneratorMeta.fn 1 "eval" 1) := by
  obtain ⟨original,g,h,changed,slot,old⟩ := CallArguments.Names.replacement
  exact ⟨original,(g,h),store_trace.mpr ((declare_eq ..).trans changed),slot,old⟩

def observe (strict : Bool) (d : Definition) : Code Declarations (List V) :=
  (declare strict d).bind fun _ => .read fun s =>
    fetch (VariableGlobal.value s.1 (.name (name d))) fun
    | .object i => (isolate s.2 (access i (key "name") 1)).bind fun x =>
        (isolate s.2 (access i lengthKey 1)).bind fun n => .done [.object i,x.1,n.1]
    | _ => .blocked "not a function name"

theorem observe_eq (strict d) :
    view (observe strict d) starting = CallArguments.Names.observe strict d := by
  rw [observe,next,declare_eq,CallArguments.Names.observe]
  apply continue_eq; rintro ⟨g,h⟩
  rw [view,effect,← view,fetching]
  apply continue_eq; intro v
  cases v with
  | object i =>
    dsimp only
    rw [after,isolate_eq,access_eq]
    rcases Objects.get CallArguments.inaccessible h i (key "name") (.object i) 1 with _|⟨r,z⟩
    · rfl
    · cases r with
      | normal x =>
        rw [some_bind,some_bind]
        dsimp only
        dsimp only [Pure.pure]
        rw [Option.map_some,some_bind,after,isolate_eq,access_eq]
        dsimp only
        rcases Objects.get CallArguments.inaccessible h i lengthKey (.object i) 1 with _|⟨r,t⟩
        · rfl
        · cases r <;> rfl
      | _ => rfl
  | _ => rfl

def paramCall (strict : Bool) (v : V) : Code Declarations (List V) :=
  (declare strict .parameterEval).bind fun _ => .read fun s =>
  fetch (VariableGlobal.value s.1 (.name "eval")) fun original =>
    let env := [("eval",original),("evalValue",v),("exprCallCount",num 0)]
    let active := enter strict ["eval"] [v] env
    fetch (active.get "eval") fun formalValue =>
    fetch (active.get "evalValue") fun argument =>
    fetch (active.get "exprCallCount") fun count =>
    fetch (LexicalInit.plusOne count) fun next =>
    fetch (VariableGlobal.value s.1 (.name "eval")) fun current =>
      .done [flag (decide (formalValue = argument)),next,current]

theorem param_eq (strict v) : view (paramCall strict v) starting =
    CallArguments.Names.paramCall strict v := by
  rw [paramCall,next,declare_eq,CallArguments.Names.paramCall]
  apply continue_eq; rintro ⟨g,h⟩
  rw [view,effect,← view]
  dsimp only
  repeat (rw [fetching]; apply continue_eq; intro)
  rfl

end JsProof.Test262.CallArgumentsComposition
