import JModelIteratorFromGetter
import JModelIteratorFromDrain

/-!
Getter and callback counts are read at three distinct points. Initialization belongs to the trace and conversion and draining are related to the exact heaps at those points.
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

open IteratorFrom (Counted Counters)

def localNumber (name : String) (n : Values.Number) (k : Code Memory Subject) : Code Memory Subject :=
  .read fun h => .write (setLocal h name true (.primitive (.number n))) k

def setup (c : Counted) : Code Memory Subject :=
  localNumber "nextGets" c.start.gets <| localNumber "nextCalls" c.start.calls <|
    getter (some c.generated)

theorem setup_eq (c : Counted) :
    effect (setup c) initial = (IteratorFrom.setup c).map ConcatPlan.pack :=
  by rw [setup,localNumber,effect,effect,localNumber,effect,effect,getter_eq]; rfl

def expect (c : Counters) (k : Code Memory Unit) : Code Memory Unit :=
  .read fun h => insist (decide (localValue h "nextGets" = some (.primitive (.number c.gets)) ∧
    localValue h "nextCalls" = some (.primitive (.number c.calls)))) k

theorem expect_eq (c : Counters) (k : Code Memory Unit) (h : Memory) :
    store (expect c k) h = (IteratorFrom.check h c >>= fun _ => store k h) := by
  rw [expect,store_read,store_test,IteratorFrom.check]

def counted (c : Counted) : Code Memory Unit :=
  (setup c).bind fun (env,v) =>
    expect c.before <| (make env v).bind fun w =>
      expect c.after <| (toArray env w).bind fun _ => expect c.endAt (.done ())

theorem counted_eq (c : Counted) : store (counted c) initial = IteratorFrom.counted c := by
  rw [counted,store_subject (setup_eq _),IteratorFrom.counted]
  apply continue_eq
  rintro ⟨env,v,h⟩
  dsimp only
  rw [expect_eq,store_bind,make_eq]
  apply continue_eq
  intro _
  apply continue_eq
  rintro ⟨w,t⟩
  rw [expect_eq,store_then,to_array_eq]
  apply continue_eq
  intro _
  apply continue_eq
  intro z
  rw [expect_eq]
  rfl

theorem snapshots {c : Counted} {z : Memory} (ran : Ends (counted c) initial () z) :
    ∃ env v h w t, Ends (setup c) initial (env,v) h ∧ IteratorFrom.check h c.before = some () ∧
      Ends (make env v) h w t ∧ IteratorFrom.check t c.after = some () ∧
      Ends (toArray env w) t () z ∧ IteratorFrom.check z c.endAt = some () := by
  rw [relation,store_iff,counted_eq] at ran
  obtain ⟨env,v,h,w,t,ready,before,converted,after,driven,final⟩ := IteratorFrom.snapshots ran
  refine ⟨env,v,h,w,t,?_,before,?_,after,?_,final⟩
  · rw [relation,Flow.Linear.runs_iff,setup_eq,ready]; rfl
  · rw [relation,Flow.Linear.runs_iff,make_eq]; exact converted
  · rw [relation,store_iff,to_array_eq]; exact driven

end JsProof.JSCert.Registered.FromClient
