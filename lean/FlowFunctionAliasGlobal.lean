import FlowFunctionAliasArgument

/-!
Installing parameters' source values on the Script global. A missing
assignment target is checked before touching the data descriptor.
Configurable implicit properties can only arise in the sloppy path.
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

open FunctionAlias.Copy (first declared setupGlobals)

def set (strict : Bool) (name : String) (x : V) : Code Object Unit := .read fun o =>
  let k := key name
  if strict && (o.own k).isNone then .blocked "unresolved strict assignment"
  else fetch (o.replacement k x) fun d => .write (o.put k d) (.done ())

theorem set_eq (strict name x o) :
    store (set strict name x) o = FunctionAlias.Copy.set strict o name x := by
  rw [set,store_read,FunctionAlias.Copy.set]
  dsimp only
  split
  · rfl
  · rw [store_fetch]; rfl

def setupOuter (strict : Bool) (form : Form) (a b : Text) : Code Object Unit :=
  (if form = .declaration then (.done () : Code Object Unit)
    else set strict first (.object 5)).bind fun _ =>
  (set strict "x" (num 1)).bind fun _ =>
  (set strict "y" (num 2)).bind fun _ =>
  (set strict "a" (text a)).bind fun _ =>
  set strict "b" (text b)

theorem outer_eq (fixed form strict a b) :
    store (setupOuter strict form a b) (declared fixed form) = setupGlobals fixed form strict a b := by
  rw [setupOuter,store_then,setupGlobals]
  have init : ∀ o, store (if form = .declaration then (.done () : Code Object Unit)
      else set strict first (.object 5)) o =
      (if form = .declaration then pure o else FunctionAlias.Copy.set strict o first (.object 5)) := by
    intro o; split <;> first | rfl | exact set_eq ..
  rw [init]
  cases form <;> dsimp only
  all_goals
    try apply continue_eq; intro o
    rw [store_then,set_eq]
    apply continue_eq; intro t
    rw [store_then,set_eq]
    apply continue_eq; intro u
    rw [store_then,set_eq]
    apply continue_eq; intro v
    exact set_eq ..

theorem prepared {fixed} (allowed : fixed = true ∨ strict = false) (form a b) :
    ∃ o, Trace (setupOuter strict form a b) (declared fixed form) () o ∧
      o.own (key first) = some (.data (.object 5) true true (!fixed && form == .expression)) ∧
      o.own (key "x") = some (.data (num 1) true true false) ∧
      o.own (key "a") = some (.data (text a) true true false) ∧
      o.own (key "y") = some (.data (num 2) true true (!fixed)) ∧
      o.own (key "b") = some (.data (text b) true true (!fixed)) := by
  obtain ⟨o,ready,rest⟩ := FunctionAlias.Copy.descriptors allowed form a b
  exact ⟨o,store_trace.mpr ((outer_eq ..).trans ready),rest⟩

def commit (x : Code Object Unit) : Code World Unit := .read fun h =>
  (isolate h.extra.globals x).bind fun z =>
    .write {h with extra := {h.extra with globals := z.2}} (.done ())

theorem commit_eq (x : Code Object Unit) (h : World) : store (commit x) h =
    (store x h.extra.globals).map (fun o => {h with extra := {h.extra with globals := o}}) := by
  rw [commit,store_read,store_bind,isolate_eq,store_effect]
  cases store x h.extra.globals <;> rfl

end JsProof.Test262.FunctionAliasComposition
