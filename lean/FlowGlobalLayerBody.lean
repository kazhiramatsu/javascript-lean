import FlowGlobalLayerClass

/-!
Sequence the binding operations in source order, testing the
failed const write at its catch site. Each stage has an exact post-
environment to feed to the next stage or to a caller continuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalLayerComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object Key ObjectId Heap)
open Objects.TopLevel (Env find)
open Directive (key number)
open GlobalLayer (V Body room pending installed entry beforeA afterA beforeB afterB beforeC finish a b c)
variable {e t u : Env} {k : Key} {v : V} {w strict nested : Bool} {mode : Option Bool}
  {act : Body} {p : Script} {h g : Store}

open GlobalLayer (classValue LetDone ConstDone ClassDone Complete)

def letStep (strict nested : Bool) (act : Body) : Code Env Unit :=
  (reserveAll nested strict).bind fun _ =>
    (fill a act.start).bind fun _ =>
      (show Code Env Unit from match act with
        | .eliminate => .done ()
        | .assign _ y .. => updateCell strict a (number y) (.normal ())).bind fun _ =>
          check strict a act act.values.1

theorem let_ok (ok : LetDone strict nested act) :
    store (letStep strict nested act) (entry act nested) = some (afterA act nested) := by
  obtain ⟨begun,start,next,post⟩ := ok
  rw [letStep.eq_def,store_prefix ((reserveAll_eq ..).trans begun),
    store_prefix ((fill_eq ..).trans start)]
  cases act with
  | eliminate =>
    exact checked post
  | assign =>
    rw [store_prefix (updated next)];exact checked post

def constStep (strict nested : Bool) (act : Body) : Code Env Unit :=
  (remote nested b false).bind fun _ =>
    (fill b act.values.2.1).bind fun _ =>
      (show Code Env Unit from match act with
        | .eliminate => .done ()
        | .assign _ _ _ x _ => updateCell strict b (number x) .typeError).bind fun _ =>
          check strict b act act.values.2.1

theorem const_ok (ok : ConstDone strict nested act) :
    store (constStep strict nested act) (afterA act nested) = some (afterB act nested) := by
  obtain ⟨begun,start,next,post⟩ := ok
  rw [constStep.eq_def,store_prefix ((remote_eq ..).trans begun),
    store_prefix ((fill_eq ..).trans start)]
  cases act with
  | eliminate => exact checked post
  | assign =>
    rw [store_prefix (updated next)];exact checked post

def classStep (strict nested : Bool) (act : Body) : Code Env Unit :=
  (remote nested c true).bind fun _ =>
    born.bind fun result =>
      (fill c result.1).bind fun _ =>
        (show Code Env Unit from match act with
          | .eliminate => .done ()
          | .assign _ _ _ _ v => updateCell strict c (number v) (.normal ())).bind fun _ =>
            check strict c act act.values.2.2

theorem class_ok (ok : ClassDone strict nested act) :
    store (classStep strict nested act) (afterB act nested) = some (finish act nested) := by
  obtain ⟨begun,_,start,next,post⟩ := ok
  rw [classStep.eq_def,store_prefix ((remote_eq ..).trans begun),store_continue (born_eq ..),
    store_prefix ((fill_eq ..).trans start)]
  cases act with
  | eliminate =>
    exact checked post
  | assign =>
    rw [store_prefix (updated next)];exact checked post

def body (strict nested : Bool) (act : Body) : Code Env Unit :=
  (enter nested act).bind fun _ =>
    (letStep strict nested act).bind fun _ =>
      (constStep strict nested act).bind fun _ => classStep strict nested act

theorem body_ok (ok : Complete strict nested act) :
    store (body strict nested act) blank = some (finish act nested) := by
  rw [body,store_prefix (enter_eq ..),store_prefix (let_ok ok.1),store_prefix (const_ok ok.2.1)]
  exact class_ok ok.2.2.1

theorem retained (ok : Complete strict nested act) (ran : Trace (body strict nested act) blank () t) :
    t.target = (entry act nested).target ∧
    Trace (load strict a) t act.values.1 t ∧ Trace (load strict b) t act.values.2.1 t ∧
      Trace (load strict c) t act.values.2.2 t := by
  have eq := Option.some.inj ((store_trace.mp ran).symm.trans (body_ok ok))
  subst t
  obtain ⟨_,_,_,target,x,y,z⟩ := ok
  exact ⟨target,trace_iff.mpr (load_eq x),trace_iff.mpr (load_eq y),trace_iff.mpr (load_eq z)⟩

end JsProof.Test262.GlobalLayerComposition
