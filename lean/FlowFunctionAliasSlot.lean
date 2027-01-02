import FlowFunctionAliasCopy

/-!
An escaping object retains an independently allocated receiver. Its
reference is written to either a fresh lexical cell or the global object.
The caller checks the binding, then follows the returned object's slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionAliasComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Calls Key)
open Values (Text)
open GeneratorMeta (V num key str flag)
open FunctionReturn (World State Frame Env enter setup readAt putAt)
open FunctionNew (Form base)
open FunctionAlias (Mode)
open FunctionAlias.Copy (text)
open FunctionNewComposition (ordinary ordinary_eq)
open FunctionReturnComposition (declare declare_eq read read_eq put put_eq result result_eq
  inspect inspect_eq create create_eq lift lift_bind start answer answer_iff after peeking seeing)
open EvalBaseComposition (fresh fresh_eq Compiled Models)
variable {A B S : Type} {h t : World} {i j : ObjectId} {x y : V}
  {strict : Bool} {p : FunctionAlias.Program}

open FunctionAlias.Slot (localOrGlobal context returned retained)
open FunctionAlias.Copy (get)

def bindObj (shared : Bool) (f : Frame) (obj : ObjectId) : Code World Frame :=
  if shared then (commit (set f.strict "obj" (.object obj))).bind fun _ => .done f
  else .done (f.assign "obj" (.object obj))

theorem bindObj_eq (shared f obj h) :
    effect (bindObj shared f obj) h = FunctionAlias.Slot.bind shared f h obj := by
  rw [bindObj,FunctionAlias.Slot.bind]
  split
  · rw [resume,commit_eq,set_eq]
    cases FunctionAlias.Copy.set f.strict h.extra.globals "obj" (.object obj) <;> rfl
  · rfl

def link (strict shared : Bool) (x y : V) : Compiled State :=
  result fun i =>
    let f := enter strict [] []
    let g := if shared then f else f.assign "obj" .undef
    (put i "prop" x).bind fun _ =>
      (fresh {prototype := some 0}).bind fun j =>
      (bindObj shared g j).bind fun a => .read fun h =>
        fetch (localOrGlobal a h) fun
        | .object target =>
          (put target "prop" y).bind fun _ =>
          (put target "slot" (.object i)).bind fun _ => .read fun t =>
            fetch (localOrGlobal a t) fun v => .done (.returned v)
        | _ => .blocked "expected the escaping object"

theorem link_eq (strict shared x y) :
    Models (FunctionAlias.Slot.body strict shared x y) (link strict shared x y) := by
  apply result_eq
  intro i h
  dsimp only
  rw [resume,put_eq]
  apply continue_eq; intro a
  rw [sequence,fresh_eq]
  rw [show ∀ {A B : Type} (v : A) (k : A → Option B), (some v >>= k) = k v from
    fun _ _ => rfl]
  rw [sequence,bindObj_eq]
  apply continue_eq; rintro ⟨f,t⟩
  dsimp only [effect]
  apply lookup_eq; intro target
  cases target with
  | object j =>
    dsimp only
    rw [resume,put_eq]
    apply continue_eq; intro u
    rw [resume,put_eq]
    apply continue_eq; intro v
    exact Flow.Linear.lookup _ _ _
  | _ => rfl

def outside : Code World V := .read fun h =>
  match get h.extra.globals "obj" with
  | none => .done (str "undefined")
  | some (.object i) => read i "prop"
  | _ => .blocked "unexpected global object"

theorem outside_eq (h : World) : effect outside h =
    (match get h.extra.globals "obj" with
    | none => some (str "undefined")
    | some (.object i) => readAt h i "prop"
    | _ => none).map (fun v => (v,h)) := by
  rw [outside,effect]
  cases get h.extra.globals "obj" with
  | none => rfl
  | some v => cases v <;> first | rfl | exact read_eq ..

def followSlot (strict shared : Bool) (x y : V) :=
  inspect (link strict shared x y) fun j =>
    outside.bind fun external => (read j "prop").bind fun a =>
    (read j "slot").bind fun
    | .object receiver => (read receiver "prop").bind fun b => .done [external,a,b]
    | _ => .blocked "missing receiver"

theorem linked (strict shared x y) :
    Trace (create (link strict shared x y)) (context shared) (.normal (.object 7)) (returned shared x y) ∧
      Trace (read 7 "slot") (returned shared x y) (.object 6) (returned shared x y) ∧
      Trace (read 6 "prop") (returned shared x y) x (returned shared x y) := by
  obtain ⟨made,slot,prop,_⟩ := retained strict shared x y
  exact ⟨trace_iff.mpr ((create_eq (link_eq strict shared x y) _).trans
    (FunctionNew.Base.construct_iff.mpr made)),trace_iff.mpr ((read_eq ..).trans
      (congrArg (Option.map (fun v => (v,_))) slot)),trace_iff.mpr ((read_eq ..).trans
      (congrArg (Option.map (fun v => (v,_))) prop))⟩

theorem followSlot_eq (strict shared x y) :
    answer (followSlot strict shared x y) (context shared) = FunctionAlias.Slot.run strict shared x y := by
  rw [followSlot,inspect_eq (link_eq strict shared x y),FunctionAlias.Slot.run]
  apply continue_eq; rintro ⟨out,t⟩
  cases out with
  | normal v =>
    cases v with
    | object i =>
      dsimp only
      rw [peeking (outside_eq t)]
      cases get t.extra.globals "obj" with
      | none =>
        dsimp only
        rw [show ∀ {A B : Type} (v : A) (k : A → Option B), (some v >>= k) = k v from
          fun _ _ => rfl]
        rw [peeking (read_eq ..)]; apply continue_eq; intro a
        rw [peeking (read_eq ..)]; apply continue_eq; intro receiver
        cases receiver with
        | object j => dsimp only; rw [peeking (read_eq ..)]; rfl
        | _ => rfl
      | some x =>
        cases x with
        | object j =>
          dsimp only
          apply continue_eq; intro external
          rw [peeking (read_eq ..)]; apply continue_eq; intro a
          rw [peeking (read_eq ..)]; apply continue_eq; intro receiver
          cases receiver with
          | object j => dsimp only; rw [peeking (read_eq ..)]; rfl
          | _ => rfl
        | _ => rfl
    | _ => rfl
  | _ => rfl

end JsProof.Test262.FunctionAliasComposition
