import FlowFunctionReturnOverride

/-!
Interleaving global binding updates and receiver writes in source order.
A constructor argument outside the formal list is still retrieved through
the arguments projection. Every read observes the installed poststate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionReturnComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Calls Key)
open Values (Text)
open GeneratorMeta (V num key str flag)
open FunctionReturn (World State Frame Closure Mode Env enter reject setup readAt putAt)
variable {A B : Type} {h t u : World} {i j : ObjectId} {x y : V}
  {strict : Bool} {p : FunctionReturn.Program}
open EvalBaseComposition (fresh fresh_eq Models Compiled)
open FunctionNew.Base (Body returned)
open FunctionNewComposition (ordinary ordinary_eq contains contains_eq)
variable {source : Body State} {impl : Compiled State}

def globalSlot (name : String) (v : V) : Code World Unit := .read fun h =>
  let k := key name
  let o := h.extra.globals
  fetch (o.replacement k v) fun d =>
    .write {h with extra := {h.extra with globals := o.put k d}} (.done ())

theorem global_eq (name v) (h : World) :
    store (globalSlot name v) h = FunctionReturn.Globals.store h name v := by
  rw [globalSlot,store_read,FunctionReturn.Globals.store]; dsimp only; rw [store_fetch]; rfl

def assignAll (strict : Bool) (volume color a b c d : V) : Compiled State := fun i =>
  let f := enter strict ["arg1","arg2"] [a,b,c,d]
  (put i "volume" volume).bind fun _ =>
    (globalSlot "color" color).bind fun _ =>
      fetch (f.get "arg1") fun idValue =>
        (put i "id" idValue).bind fun _ => fetch (f.get "arg2") fun bottom =>
          (globalSlot "bottom" bottom).bind fun _ =>
            (put i "top" (f.argument 2)).bind fun _ =>
              (globalSlot "left" (f.argument 3)).bind fun _ => .done (.normal .undef)

theorem assignAll_eq (strict volume color a b c d) :
    Models (FunctionReturn.Globals.body strict volume color a b c d)
      (assignAll strict volume color a b c d) := by
  intro i h
  dsimp only [assignAll,FunctionReturn.Globals.body]
  rw [resume,put_eq]
  apply continue_eq; intro t
  rw [resume,global_eq]
  apply continue_eq; intro u
  apply lookup_eq; intro idValue
  rw [resume,put_eq]
  apply continue_eq; intro v
  apply lookup_eq; intro bottom
  rw [resume,global_eq]
  apply continue_eq; intro w
  rw [resume,put_eq]
  apply continue_eq; intro z
  rw [resume,global_eq]; rfl

open FunctionReturn.Globals (Input)

def fields (strict : Bool) (t : Input) : Compiled State :=
  assignAll strict (num t.volume) (.primitive (.text t.color)) (num t.id)
    t.bottom.value t.top.value t.left.value

theorem fields_eq (strict t) : Models (Input.fields t strict) (fields strict t) :=
  assignAll_eq _ _ _ _ _ _ _

def readings (i : ObjectId) : Code World (List V) :=
  (read i "color").bind fun a => (read i "volume").bind fun b =>
    (read i "bottom").bind fun c => (read i "id").bind fun d =>
      (read i "left").bind fun e => (read i "top").bind fun f => .done [a,b,c,d,e,f]

theorem readings_eq (i h) : answer (readings i) h = FunctionReturn.Globals.readings h i := by
  rw [readings,FunctionReturn.Globals.readings]
  repeat (rw [peeking (read_eq ..)]; apply continue_eq; intro)
  rfl

theorem observations (strict t) :
    answer (inspect (fields strict t) readings) FunctionReturn.Globals.realm =
      FunctionReturn.Globals.observe strict t := by
  rw [inspect_eq (fields_eq strict t),FunctionReturn.Globals.observe]
  apply continue_eq
  rintro ⟨r,h⟩
  cases r with
  | normal v => cases v <;> first | exact readings_eq .. | rfl
  | _ => rfl

end JsProof.Test262.FunctionReturnComposition
