import FlowFunctionComputeCall

/-!
The two additions use values read before either write. The first
assignment has already modified the formal when the second executes.
The frame keeps the original arguments and the live alias map.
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

open FunctionCompute.Parameters (readBack prefixCall nested)

def formal (name : String) : Code Frame V := .read fun f => fetch (f.get name) .done

theorem formal_eq (name) (f : Frame) :
    effect (formal name) f = (f.get name).map fun v => (v,f) := by
  rw [formal,effect];cases f.get name <;> rfl

def increment : Code Frame Unit := .read fun f =>
  fetch (f.get "arg") fun x =>
    fetch (LexicalInit.plusOne x) fun y => .write (f.assign "arg" y) (.done ())

theorem increment_eq (strict arg) :
    store increment (enter strict ["arg"] [arg]) = prefixCall strict arg := by
  rw [increment,store_read,store_fetch,prefixCall]
  apply continue_eq; intro x
  rw [store_fetch];rfl

def update : Code Frame Unit := .read fun f =>
  fetch (f.get "arg1") fun a =>
  fetch (f.get "arg2") fun b =>
  fetch (f.get "arg3") fun c =>
  fetch (ObjectBox.plus b c) fun u =>
    .write (f.assign "arg2" u) <| .read fun g =>
    fetch (ObjectBox.plus a u) fun v =>
      .write (g.assign "arg1" v) (.done ())

def entered (strict : Bool) (x y z : V) := enter strict ["arg1","arg2","arg3"] [x,y,z]

theorem update_eq (strict x y z) :
    store update (entered strict x y z) = nested strict x y z := by
  rw [entered,update,store_read,nested]
  repeat (rw [store_fetch]; apply continue_eq; intro)
  rw [store_write,store_read,store_fetch];rfl

theorem aliasing {x y z a b : V} (inner : ObjectBox.plus y z = some a)
    (outer : ObjectBox.plus x a = some b) (strict : Bool) :
    ∃ f, Trace update (entered strict x y z) () f ∧
      f.get "arg1" = some b ∧ f.get "arg2" = some a ∧ f.get "arg3" = some z ∧
      f.argument 0 = (if strict then x else b) ∧
      f.argument 1 = (if strict then y else a) ∧ f.actual = [x,y,z] := by
  obtain ⟨f,ran,post⟩ := FunctionCompute.Parameters.both_written inner outer strict
  exact ⟨f,store_trace.mpr ((update_eq ..).trans ran),post⟩

def back (body : Code Frame Unit) (name : String) : Code Frame V :=
  body.bind fun _ => formal name

theorem back_eq (body name f) :
    view (back body name) f = readBack name (store body f) := by
  rw [back,next,readBack]
  apply continue_eq; intro g
  exact seeing (formal_eq ..)

end JsProof.Test262.FunctionComputeComposition
