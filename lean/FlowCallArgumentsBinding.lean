import FlowCallArgumentsCell

/-!
The declaration test precedes argument-object installation. An explicit
formal named arguments gets a normal parameter cell. An earlier return
preempts the initializer for the local var of the same name.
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

open CallArguments.BindingScope (Activation Context install ordinary formal prior Captured)

def installFrame (strict : Bool) (ctx : Context) (args : List V) (outer : Env) : Code Activation Unit :=
  let f := enter strict (if ctx.inParameters then ["arguments"] else []) args outer
  .write ⟨f,none⟩ (.read fun a =>
    if ctx.needed then .write ⟨a.frame.assign "arguments" (.object 1),
        some (make (ctx.unmapped strict) args)⟩ (.done ())
    else .done ())

def blank : Activation := ⟨enter false [] [],none⟩

theorem install_eq (strict ctx args outer current) :
    store (installFrame strict ctx args outer) current = some (install strict ctx args outer) := by
  rw [installFrame,install]
  dsimp only
  rw [store_write,store_read]; split <;> rfl

def binding : Code Activation V := .read fun s => fetch (s.frame.get "arguments") .done

theorem binding_eq (s) :
    effect binding s = (s.frame.get "arguments").map (fun x => (x,s)) := by
  rw [binding,effect]; cases s.frame.get "arguments" <;> rfl

def removeBinding : Code Activation Bool := .read fun s =>
  insist (!s.frame.strict) (fetch (FunctionReturn.fetch "arguments" s.frame.localNames) fun _ =>
    .done false)

theorem removeBinding_eq (s) :
    effect removeBinding s = CallArguments.BindingScope.removeBinding s := by
  rw [removeBinding,effect,test,CallArguments.BindingScope.removeBinding]
  apply continue_eq; intro _
  rw [Flow.Linear.lookup]; rfl

def deleteBinding (strict ask : Bool) (args : List V) : Code Activation (List V) :=
  (installFrame strict {} args []).bind fun _ => removeBinding.bind fun ok =>
    if ask then binding.bind fun
      | .object _ => .done [str "object"]
      | _ => .blocked "expected arguments"
    else .done [flag ok]

theorem deleteBinding_eq (strict ask args) :
    view (deleteBinding strict ask args) blank = CallArguments.deleteBinding strict ask args := by
  rw [deleteBinding,next,install_eq,some_bind,after,removeBinding_eq,CallArguments.deleteBinding]
  apply continue_eq; rintro ⟨ok,s⟩
  dsimp only; split
  · rw [peeking (binding_eq ..)]; apply continue_eq; intro x; cases x <;> rfl
  · rfl

def enterFormal (args : List V) (outer : Env) :=
  installFrame false {inParameters := true} args outer

theorem enterFormal_eq (args outer current) :
    store (enterFormal args outer) current = some (install false {inParameters := true} args outer) :=
  install_eq ..

def formalValue (n : Nat) : Code Activation (List V) :=
  (enterFormal [num n] []).bind fun _ => binding.bind fun v => .done [v]

theorem formal_eq (n) :
    view (formalValue n) blank = (do pure [← (formal [num n] []).get "arguments"]) := by
  rw [formalValue,next,enterFormal_eq,some_bind,peeking (binding_eq ..)];rfl

def overwrite (v : V) (args : List V) (early : Bool) : Code Activation (List V) :=
  (installFrame false {} args [("THE_ANSWER",v)]).bind fun _ =>
    if early then binding.bind fun
      | .object _ => .done [str "object"]
      | _ => .blocked "expected object"
    else .read fun s => fetch (s.frame.get "THE_ANSWER") fun x =>
      .write {s with frame := s.frame.assign "arguments" x} (binding.bind fun w => .done [w])

theorem overwrite_eq (v args early) : view (overwrite v args early) blank =
    (do pure [← CallArguments.BindingScope.overwrite v args early]) := by
  rw [overwrite,next,install_eq,some_bind]
  cases early <;> rfl

theorem timing (v args) :
    let first := install false {} args [("THE_ANSWER",v)]
    Trace (overwrite v args true) blank [str "object"] first ∧
      Trace (overwrite v args false) blank [v] {first with frame := first.frame.assign "arguments" v} :=
  ⟨trace_iff.mpr rfl,trace_iff.mpr rfl⟩

def two (a b : Text) : Code Activation (List V) :=
  let env := prior (string a)
  (enterFormal [] env).bind fun _ => binding.bind fun
  | .primitive .undef =>
    (enterFormal [string b] env).bind fun _ => binding.bind fun x => .done [str "undefined",x]
  | _ => .blocked "implicit argument was not undefined"

def outer (a b : Text) : Code Activation (List V) :=
  let env := prior (string a)
  (installFrame false {} [] env).bind fun _ => binding.bind fun x =>
  fetch (CallArguments.noText x) fun first =>
  (installFrame false {} [string b] env).bind fun _ => binding.bind fun y =>
  fetch (CallArguments.noText y) fun second => .done [first,second]

theorem two_eq (strict a b x y) :
    view (two a b) blank = CallArguments.execute strict (.twoCalls a b x y) := rfl

theorem outer_eq (strict a b) :
    view (outer a b) blank = CallArguments.execute strict (.outer a b) := rfl

end JsProof.Test262.CallArgumentsComposition
