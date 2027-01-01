import FlowTemporalOptionsFailure
import FlowTemporalOptionsConvert
import FlowTemporalPath

/-!
Authenticate the built-in and actual member on each request. Preserve the
bag address across the other operand conversion, and allocate a RangeError
in the same realm only after the failing operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOptionsComposition
open Objects Objects.Temporal TemporalOptions
open TemporalInvalid (Site Live Ready)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff)
open TemporalInvalidComposition (test_step)
open Values (Text)
open Flow (Runs)
variable {S : Type} {w t u v : World S} {r : TemporalInvalid.Realm} {strict : Bool}
  {p : TemporalOptions.Program} {sys : Machine S} {i j a : ObjectId} {x : Text}
  {k : Options.Kind} {lookup : Options.Lookup} {s err : Options.Step}
  {order : List Options.Step} {keys : List Options.Field}

open TemporalInvalidComposition (member member_step)
open TemporalWorld (path path_step)

def request (strict : Bool) (r : TemporalInvalid.Realm) (p : TemporalOptions.Program)
    (i j : ObjectId) (x : Text) : Code S Unit :=
  seq (path strict {} r.root r.fn p.site.target) <|
  seq (ensure (r.calls r.fn)) <|
  seq (member r p.site (p.receiver i j)) <|
  .read fun w =>
    seq (entry r p i j x) <|
    seq (convert r p i j) (reject r p x w.heap.nodes.length)

theorem request_iff : Runs sys (request strict r p i j x) w () t ↔
    Invoke strict r p i j x w t := by
  rw [request,path_step,test_step,Invoke]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [member_step,Runs.read_iff,seq_iff]
  constructor
  · rintro ⟨property,_,started,next⟩
    obtain ⟨entered,fresh,made⟩ := entry_iff.mp started
    obtain ⟨_,copied,read⟩ := seq_iff.mp next
    obtain ⟨_,key,observed,caught⟩ := reject_iff.mp read
    exact ⟨_,_,_,property,entered,fresh,made,convert_iff.mp copied,key,observed,caught⟩
  · rintro ⟨u,v,_,h⟩
    exact ⟨h.property,u,entry_iff.mpr ⟨h.enter,h.fresh,h.setup⟩,seq_iff.mpr
      ⟨v,convert_iff.mpr h.convert,reject_iff.mpr ⟨_,h.key,h.observed,h.rangeError⟩⟩⟩

theorem request_trace : Trace (request strict r p i j x) w () t ↔
    Invoke strict r p i j x w t := trace_iff.trans request_iff

theorem caught_push (h : TemporalInvalid.Caught r v t) :
    t = v.push (TemporalInvalid.rangeObject r) none := by
  obtain ⟨_,eq,_⟩ := h
  unfold TemporalInvalid.raiseRange at eq
  cases eq; rfl

theorem request_preserves (h : Invoke strict r p i j x w t) : w.extendsHeap t := by
  obtain ⟨_,_,_,_,_,ok⟩ := h
  rw [caught_push ok.rangeError]
  refine World.append ?_ (World.append (convert_preserves ok.convert) (World.push_preserves _ _ _))
  rw [ok.setup]; exact World.push_preserves _ _ _

theorem push_length {obj : Object} {payload : Option Payload} :
    (w.push obj payload).heap.nodes.length = w.heap.nodes.length + 1 := by
  change (w.heap.nodes ++ [obj]).length = _
  rw [List.length_append,List.length_singleton]

theorem count (ran : Trace (request strict r p i j x) w () t) :
    t.heap.nodes.length = w.heap.nodes.length + (if p.kind = .difference then 3 else 2) ∧
      t.symbol = w.symbol := by
  obtain ⟨_,_,_,_,_,ok⟩ := request_trace.mp ran
  rw [caught_push ok.rangeError]
  have h := ok.convert
  rw [Convert] at h
  split at h
  · next yes =>
    rw [ite_eq_left yes]
    cases h with
    | second _ made created =>
      rw [World.create,created.1] at made
      cases made
      rw [ok.setup]
      exact ⟨by rw [push_length,push_length,push_length],rfl⟩
  · next no =>
    rw [ite_eq_right no,← h,ok.setup]
    exact ⟨by rw [push_length,push_length],rfl⟩

end JsProof.Test262.TemporalOptionsComposition
