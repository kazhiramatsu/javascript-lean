import JModelIteratorFromTarget

/-!
Separate user calls receive argument lists while the underlying next and return callbacks record their actual lengths in different bindings. Check each count immediately after the corresponding request.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.FromClient
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open Iteration.From (Config Handle)
open Iteration.Helper (Request)
open GeneratorMeta (V key flag)
open IteratorTrace (Memory Cell data root setLocal localValue)
open IteratorPlan (Method staticRead iterProto iterCtor)
open IteratorShape (ordinary fromId functionProto)
open IteratorStream (Source)
open IteratorFrom (initial cfg hooks slot property fn onResult)
open Keyed.Constructor (nextKey valueKey doneKey)

open IteratorFrom (ObjectResult Arity)
open Assignment.Closing (returnKey)

def arityObject (next leave : ObjectResult) : Code Memory Subject :=
  .read fun h => .write (setLocal h "nextArgs" true .undef) <|
    .read fun t => .write (setLocal t "returnArgs" true .undef) <|
      (allocate IteratorFrom.func).bind fun a =>
      (allocate IteratorFrom.func).bind fun b =>
      (allocate {prototype := some root,properties :=
        [(nextKey,.fresh (.object a)),(returnKey,.fresh (.object b))]}).bind fun i =>
        .done (⟨[(a,.report "nextArgs" next),(b,.report "returnArgs" leave)],none⟩,.object i)

theorem arity_object_eq (next leave : ObjectResult) :
    effect (arityObject next leave) initial = some (ConcatPlan.pack (IteratorFrom.arityObject next leave)) :=
  rfl

def arity (x y : Arity) : Code Memory Unit :=
  (arityObject x.output y.output).bind fun (env,v) =>
    (make env v).bind fun w =>
      (request env w .next x.arguments).bind fun _ => .read fun u =>
        insist (decide (localValue u "nextArgs" = some (.primitive (.number x.expected)))) <|
          (request env w .leave y.arguments).bind fun _ => .read fun z =>
            insist (decide (localValue z "returnArgs" = some (.primitive (.number y.expected)))) (.done ())

theorem arity_eq (x y : Arity) : store (arity x y) initial = IteratorFrom.arity x y := by
  rw [arity,store_bind,arity_object_eq]
  dsimp only [Option.bind_eq_bind,Option.bind,ConcatPlan.pack]
  rw [store_bind,make_eq,IteratorFrom.arity]
  apply continue_eq
  rintro ⟨w,t⟩
  rw [store_bind,request_eq]
  apply continue_eq
  rintro ⟨a,u⟩
  rw [store_read,store_test,store_bind,request_eq]
  apply continue_eq
  intro _
  apply continue_eq
  rintro ⟨b,z⟩
  rw [store_read,store_test]
  rfl

theorem arities {x y : Arity} {z : Memory} (ran : Ends (arity x y) initial () z) :
    ∃ env v h w t a u b, Ends (arityObject x.output y.output) initial (env,v) h ∧
      Ends (make env v) h w t ∧ Ends (request env w .next x.arguments) t a u ∧
      localValue u "nextArgs" = some (.primitive (.number x.expected)) ∧
      Ends (request env w .leave y.arguments) u b z ∧
      localValue z "returnArgs" = some (.primitive (.number y.expected)) := by
  rw [relation,store_iff,arity_eq] at ran
  obtain ⟨env,v,h,w,t,a,u,b,obj,made,first,got,second,last⟩ := IteratorFrom.arity_checks ran
  refine ⟨env,v,h,w,t,a,u,b,?_,?_,?_,got,?_,last⟩
  · rw [relation,Flow.Linear.runs_iff,arity_object_eq,obj]; rfl
  · rw [relation,Flow.Linear.runs_iff,make_eq]; exact made
  · rw [relation,Flow.Linear.runs_iff,request_eq]; exact first
  · rw [relation,Flow.Linear.runs_iff,request_eq]; exact second

end JsProof.JSCert.Registered.FromClient
