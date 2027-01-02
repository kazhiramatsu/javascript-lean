import FlowGlobalLayerCells

/-!
The caller either runs a single script with three declarations,
or asks the host to evaluate one declaration per Script. The latter
reserves each cell on entry to that Script, in sloppy mode. Only the
assignment series first prevents extensions in that configuration.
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

def blank : Env := ⟨{},[]⟩

def enter (nested : Bool) (act : Body) : Code Env Unit :=
  match act with
  | .assign .. =>
    if nested then modify (fun e : Env => {e with target := {e.target with extensible := false}})
    else .done ()
  | .eliminate => .done ()

theorem enter_eq (nested act) :
    store (enter nested act) blank = some (entry act nested) := by
  cases act <;> cases nested <;> rfl

def reserveAll (nested strict : Bool) : Code Env Unit :=
  (reserve (if nested then false else strict) a true).bind fun _ =>
    if nested then .done () else
      (reserve strict b false).bind fun _ => reserve strict c true

theorem reserveAll_eq (nested strict e) :
    store (reserveAll nested strict) e = GlobalLayer.reserveAll nested strict e := by
  rw [reserveAll,store_then,reserve_eq,GlobalLayer.reserveAll]
  apply continue_eq; intro t
  cases nested with
  | true => rfl
  | false =>
    rw [ite_eq_right (by decide),store_then,reserve_eq]
    apply continue_eq; intro u
    exact reserve_eq ..

def remote (nested : Bool) (k : Key) (w : Bool) : Code Env Unit :=
  if nested then reserve false k w else .done ()

theorem remote_eq (nested k w e) :
    store (remote nested k w) e = GlobalLayer.call nested k w e := by
  cases nested with
  | false => rfl
  | true => exact reserve_eq ..

def check (strict : Bool) (k : Key) (act : Body) (v : V) : Code Env Unit :=
  match act with
  | .eliminate =>
    (erase strict k).bind fun result =>
      require (result = false) <|
      (load strict k).bind fun seen => require (seen = v) (.done ())
  | .assign .. =>
    (load strict k).bind fun seen =>
      require (seen = v) <| .read fun e =>
        require (e.target.own k = none) (.done ())

theorem checked (ok : GlobalLayer.endOf strict k act e v e) :
    store (check strict k act v) e = some e := by
  obtain ⟨found,rest⟩ := ok
  cases act with
  | eliminate =>
    obtain ⟨_,erased⟩ := rest
    rw [check,store_continue ((erase_eq ..).trans erased),require,ite_eq_left rfl,
      store_continue (load_eq found),require,ite_eq_left rfl];rfl
  | assign =>
    obtain ⟨absent,_⟩ := rest
    rw [check,store_continue (load_eq found),require,ite_eq_left rfl,store_read,require,ite_eq_left absent]
    rfl

def updateCell (strict : Bool) (k : Key) (v : V) (expected : Objects.Completion Unit) :
    Code Env Unit :=
  (write strict k v).bind fun result => require (result = expected) (.done ())

theorem updated {out : Objects.Completion Unit}
    (ok : GlobalLayer.write strict e k v = some (out,t)) :
    store (updateCell strict k v out) e = some t := by
  rw [updateCell,store_continue ((write_eq ..).trans ok),require,ite_eq_left rfl];rfl

end JsProof.Test262.GlobalLayerComposition
