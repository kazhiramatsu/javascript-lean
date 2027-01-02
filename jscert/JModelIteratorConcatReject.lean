import JModelIteratorConcatBatch
import Test262IteratorConcatOpen

/-!
Missing methods, invalid inputs and throwing getters are checked while collecting methods. A bad iterator result requires a prior successful capture and an actual first next request.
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

def reject (a : Actions) (args : List V) (err : String) : Code Memory Unit :=
  .read fun h => insist (installed h) <|
    (ConcatPlan.prepare (core a) Symbols.Constant.iterator.id args).bind fun exit =>
      .read fun t => insist (!(data t).invalid) <|
        insist (IteratorTrace.found t (some err) (exit.map (fun _ => .undef))) (.done ())

theorem reject_eq (a : Actions) (args : List V) (err : String) (h : Memory) :
    store (reject a args err) h = IteratorConcatOpen.rejected a h args err := by
  rw [reject,store_read,store_test,IteratorConcatOpen.rejected]
  apply continue_eq
  rintro ⟨⟩
  rw [store_bind,ConcatPlan.prepare_eq]
  apply continue_eq
  rintro ⟨exit,t⟩
  rw [store_read,store_test,store_test]
  rfl

def invalid (x : Argument) : Code Memory Unit :=
  (emit (fun h => IteratorConcatOpen.argument h x)).bind fun v =>
    reject IteratorInner.methodEffects [v] "TypeError"

theorem invalid_eq (x : Argument) (h : Memory) :
    store (invalid x) h = IteratorConcatOpen.invalid h x := by
  rw [invalid,store_bind,emit_effect]
  exact reject_eq _ _ _ _

def badResult (x : Primitive) : Code Memory Unit :=
  .read fun h =>
    let (a,i,t) := IteratorConcatOpen.wrapper h x
    .write t <| (begin a [.object i]).bind fun s =>
      (ask a s .next).bind fun
        | (_, .typeError) => .done ()
        | _ => .blocked "expected a TypeError while opening the iterator"

theorem bad_eq (x : Primitive) (h : Memory) :
    store (badResult x) h = IteratorConcatOpen.openError h x := by
  rw [badResult,store_read,store_write,store_bind,begin_eq,IteratorConcatOpen.openError]
  apply continue_eq
  rintro ⟨s,t⟩
  rw [store_ask]
  apply continue_eq
  rintro ⟨u,exit,z⟩
  cases exit <;> rfl

theorem delayed {h z : Memory} {x : Primitive} (ran : Ends (badResult x) h () z) :
    ∃ a i t s u next, IteratorConcatOpen.wrapper h x = (a,i,t) ∧
      Ends (begin a [.object i]) t s u ∧ Ends (ask a s .next) u (next,.typeError) z := by
  have done := store_iff.mp (relation.mp ran)
  rw [bad_eq,IteratorConcatOpen.openError] at done
  obtain ⟨⟨s,u⟩,one,two⟩ := GeneratorMeta.unpack done
  obtain ⟨⟨next,exit,t⟩,request,last⟩ := GeneratorMeta.unpack two
  cases exit <;> cases last
  exact ⟨_,_,_,_,_,next,rfl,ConcatClient.begin_iff.mpr one,ConcatClient.ask_iff.mpr request⟩

def order (n : Values.Number) (before after : Values.Datum) (x : Primitive) : Code Memory Unit :=
  fetch (IteratorConcatOpen.checked n before x) fun (a,xs,t) =>
    .write t <| (reject a xs "TypeError").bind fun _ =>
      .read fun z => insist (decide (localValue z "getIterator" = some (.primitive after))) (.done ())

theorem order_eq (n : Values.Number) (before after : Values.Datum) (x : Primitive) :
    store (order n before after x) initial = IteratorConcatOpen.order n before after x := by
  rw [order,store_fetch,IteratorConcatOpen.order]
  apply continue_eq
  rintro ⟨a,xs,t⟩
  dsimp only
  rw [store_write,store_then,reject_eq]
  apply continue_eq
  intro z
  rw [store_read,store_test]
  rfl

end JsProof.JSCert.Registered.ConcatOpening
