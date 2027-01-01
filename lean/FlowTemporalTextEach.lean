import FlowTemporalTextCall
import FlowTemporalTextInitialize

/-!
Factor the traversal at any prefix. The next example reads the same
array at the advanced cursor in the heap produced by earlier requests.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTextComposition
open Objects Objects.Temporal TemporalText
open GeneratorMeta (V num)
open TemporalInvalid (Site Live Ready)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff slot)
open IntrinsicOwn (Reads)
open Flow (Runs)
variable {S : Type} {w t u z : World S} {r : TemporalInvalid.Realm} {strict helpers : Bool}
  {p : TemporalText.Program} {sys : Machine S} {i a : ObjectId} {f : Family}
  {e : TemporalText.Example} {v : ISO.Reading} {b : Option ISO.Reading} {out : Answers}

variable {n : Nat} {xs ys : List TemporalText.Example}

def each (strict : Bool) (r : TemporalInvalid.Realm) (p : TemporalText.Program)
    (i a : ObjectId) : Nat → List TemporalText.Example → Code S Unit
  | _,[] => .done ()
  | n,e::rest =>
    seq (readRow a n e)
      ((request strict r p i e).bind fun _ => each strict r p i a (n+1) rest)

theorem each_iff : Runs sys (each strict r p i a n xs) w () t ↔
    ForEach strict r p i a w n xs t := by
  induction xs generalizing w n with
  | nil => exact ⟨(fun ran => by cases ran; exact .done),fun h => by cases h; exact .done⟩
  | cons e rest ih =>
    rw [each,seq_iff]
    constructor
    · rintro ⟨_,read,tail⟩
      obtain ⟨_,hit,parts,rfl⟩ := read_iff.mp read
      obtain ⟨_,_,req,rest⟩ := Runs.bind_iff.mp tail
      obtain ⟨_,_,_,_,call⟩ := request_iff.mp req
      exact .step hit parts call (ih.mp rest)
    · intro h
      cases h with
      | step hit parts call more =>
        exact ⟨_,read_iff.mpr ⟨_,hit,parts,rfl⟩,
          Runs.bind (request_iff.mpr ⟨_,_,_,_,call⟩) (ih.mpr more)⟩

theorem each_trace : Trace (each strict r p i a n xs) w () t ↔
    ForEach strict r p i a w n xs t := trace_iff.trans each_iff

theorem each_step : Trace (each strict r p i a n (e::xs)) w () t ↔
    Trace (readRow a n e) w () w ∧ ∃ ans mid, Trace (request strict r p i e) w ans mid ∧
      Trace (each strict r p i a (n+1) xs) mid () t := by
  rw [each_trace,trace_iff,read_iff]
  constructor
  · intro ok
    cases ok with
    | step hit parts req more =>
      exact ⟨⟨_,hit,parts,rfl⟩,_,_,request_trace.mpr ⟨_,_,_,_,req⟩,each_trace.mpr more⟩
  · rintro ⟨⟨_,hit,parts,_⟩,_,_,req,more⟩
    obtain ⟨_,_,_,_,call⟩ := request_trace.mp req
    exact .step hit parts call (each_trace.mp more)

theorem each_append :
    Trace (each strict r p i a n (xs ++ ys)) w () t ↔
      ∃ mid, Trace (each strict r p i a n xs) w () mid ∧
        Trace (each strict r p i a (n+xs.length) ys) mid () t := by
  induction xs generalizing n w with
  | nil =>
    rw [List.nil_append,List.length_nil,Nat.add_zero]
    constructor
    · intro tail; exact ⟨_,each_trace.mpr .done,tail⟩
    · rintro ⟨_,first,tail⟩; cases each_trace.mp first; exact tail
  | cons x xs ih =>
    have advance : n + (x::xs).length = n+1+xs.length := by
      rw [List.length_cons,Nat.add_assoc,Nat.add_comm 1]
    rw [List.cons_append,advance,each_step]
    constructor
    · rintro ⟨read,_,_,tried,rest⟩
      obtain ⟨_,prefixRun,suffixRun⟩ := ih.mp rest
      exact ⟨_,each_step.mpr ⟨read,_,_,tried,prefixRun⟩,suffixRun⟩
    · rintro ⟨_,first,last⟩
      obtain ⟨read,_,_,tried,tail⟩ := each_step.mp first
      exact ⟨read,_,_,tried,ih.mpr ⟨_,tail,last⟩⟩


theorem each_preserves (ok : ForEach strict r p i a w n xs t) : w.extendsHeap t := by
  induction ok with
  | done => exact World.unchanged _
  | step _ _ call _ ih => exact World.append (request_preserves call) ih

end JsProof.Test262.TemporalTextComposition
