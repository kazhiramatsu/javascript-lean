import JModelIteratorConcatReject

/-!
The boxed-input realm installs four prototype descriptors in order. Each primitive is evaluated and wrapped in the preceding box’s heap. Only after all arguments are ready may iterator capture begin.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ConcatOpening
open Test262 Objects
open GeneratorMeta (V)
open IteratorPlan (Binding staticRead)
open IteratorTrace (Memory Response data root setLocal localValue helperProto reserve)
open IteratorBox.Driver (Actions core byRequest property)
open IteratorConcat (Session initial installed)
open Iteration.Helper (Request phase)
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch
  isolate isolate_eq update update_eq)
open IteratorConcatOpen (Primitive Argument Box)
open ConcatClient (begin ask begin_eq store_ask each each_eq)

open IteratorConcatOpen (booleanProto numberProto bigintProto symbolProto realm actions)

def install (b : Box) : Code Memory Unit :=
  each (fun i => update fun h => IteratorConcatOpen.define b h i)
    [booleanProto,numberProto,bigintProto,symbolProto]

theorem install_eq (b : Box) :
    store (install b) realm = IteratorConcatOpen.install b :=
  each_eq (f:=IteratorConcatOpen.define b) (fun _ _ => update_eq _ _) _ _

def arguments : List Primitive → Code Memory (List V)
  | [] => .done []
  | x::xs =>
    (emit (fun h => IteratorConcatOpen.primitive h x)).bind fun v =>
      (.action (fun t => IteratorConcatOpen.wrap t v) "invalid primitive wrapper" :
        Code Memory V).bind fun a => (arguments xs).bind fun vs => .done (a::vs)

theorem args_eq (xs : List Primitive) (h : Memory) :
    effect (arguments xs) h = IteratorConcatOpen.arguments h xs := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    rw [arguments,sequence,emit_effect,IteratorConcatOpen.arguments]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [sequence,Flow.Linear.action]
    apply continue_eq
    rintro ⟨a,u⟩
    rw [sequence,ih]
    rfl

def boxed (b : Box) : Code Memory Unit :=
  (install b).bind fun _ =>
    (arguments b.args).bind fun vs =>
      (begin (actions b) vs).bind fun s =>
        (ask (actions b) s .next).bind fun
          | (_, .normal (.object _)) => .done ()
          | _ => .blocked "expected an iterator result object"

theorem boxed_eq (b : Box) : store (boxed b) realm = IteratorConcatOpen.boxed b := by
  rw [boxed,store_then,install_eq,IteratorConcatOpen.boxed]
  apply continue_eq
  intro h
  rw [store_bind,args_eq]
  apply continue_eq
  rintro ⟨vs,t⟩
  rw [store_bind,begin_eq]
  apply continue_eq
  rintro ⟨s,u⟩
  rw [store_ask]
  apply continue_eq
  rintro ⟨next,exit,z⟩
  cases exit with
  | normal v => cases v <;> rfl
  | _ => rfl

end JsProof.JSCert.Registered.ConcatOpening
