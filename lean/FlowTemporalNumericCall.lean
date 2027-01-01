import FlowTemporalNumericEntry
import FlowTemporalInvalidThrow
import FlowTemporalPath

/-!
For each attempted call, resolve its Temporal path and enter the method
before checking the selected conversion. A rejected branch never executes
the continuation. A separate allocation in the caller's realm produces
the TypeError inspected by the assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalNumericComposition
open Objects Objects.Temporal TemporalNumeric
open TemporalInvalid (Site Realm Fixture Attempt Shared)
open TemporalTypes (Fault Global TypeErrorInfo)
open GeneratorMeta (V key ascii str)
open Values (Text Datum Number)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff deterministic)
open TemporalInvalidComposition (test_step read_step)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w u z t : World S} {x v : V} {r : Realm}
  {s : Site} {e : TypeErrorInfo} {i j : ObjectId} {a : Attempt} {b : Option Fixture}
  {strict : Bool} {p : TemporalNumeric.Program} {xs ys : List Attempt} {k : Like.Route}


open TemporalInvalidComposition (catchRange catch_iff)
open TemporalTypes (Caught errors)

def reject (path : Like.Route) (x : V) : Code S Unit :=
  ensure (!Like.passes path x)

theorem reject_iff :
    Runs sys (reject k x) w () t ↔ Like.Rejected k x w.heap ∧ w = t := by
  rw [reject,ensure_iff,Like.rejected_iff,Bool.not_eq_true']

def conversion (r : Realm) (e : TypeErrorInfo) (s : Site) (x : V) : Code S Unit :=
  match route s with
  | none => .blocked "unsupported numeric route"
  | some k => seq (reject k x) (catchRange (errors r e .type))

theorem conversion_iff :
    Runs sys (conversion r e s x) w () t ↔
    ∃ k, route s = some k ∧ Like.Rejected k x w.heap ∧ Caught r e w t .type := by
  rw [conversion]
  cases found : route s with
  | none =>
    exact ⟨(fun bad => by cases bad),fun ⟨_,bad,_⟩ => by cases bad⟩
  | some k =>
    rw [seq_iff]
    constructor
    · rintro ⟨_,stop,after⟩
      obtain ⟨bad,rfl⟩ := reject_iff.mp stop
      exact ⟨k,rfl,bad,catch_iff.mp after⟩
    · rintro ⟨_,eq,bad,caught⟩
      cases eq
      exact ⟨_,reject_iff.mpr ⟨bad,rfl⟩,catch_iff.mpr caught⟩

def call (strict : Bool) (r : Realm) (e : TypeErrorInfo) (s : Site)
    (i : ObjectId) (x : V) (a : Attempt) : Code S Unit :=
  seq (TemporalWorld.path strict {} r.root r.fn s.target) <|
    seq (ensure (r.calls r.fn)) <| seq (entry r s i x a) (conversion r e s x)

theorem call_iff :
    Runs sys (call strict r e s i x a) w () t ↔ Call strict r e s i x a w t := by
  rw [call,TemporalWorld.path_step,test_step,seq_iff,Call]
  refine and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun _ => ?_))
  rw [entry_iff,conversion_iff]
  exact ⟨fun ⟨ent,k,got⟩ => ⟨k,ent,got⟩,fun ⟨k,ent,got⟩ => ⟨ent,k,got⟩⟩

theorem caught_frame {fault : Fault} (h : Caught r e w t fault) :
    t = w.push (TemporalInvalid.rangeObject (errors r e fault)) none ∧
    w.extendsHeap t ∧ t.heap.nodes.length = w.heap.nodes.length + 1 := by
  obtain ⟨_,raised,_⟩ := h
  unfold TemporalInvalid.raiseRange at raised
  cases raised
  exact ⟨rfl,World.push_preserves _ _ _,by
    simp only [World.push,Heap.allocate,List.length_append,List.length_singleton]⟩

theorem call_frame (ok : Call strict r e s i x a w t) : w.extendsHeap t := by
  obtain ⟨_,_,u,_,made,_,_,caught⟩ := ok
  exact World.append (entry_frame made) (caught_frame caught).2.1

end JsProof.Test262.TemporalNumericComposition
