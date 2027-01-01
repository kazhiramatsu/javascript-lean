import FlowTemporalInvalidAttempt

/-!
Model a dense forEach traversal from an arbitrary index. Splitting the
rows keeps the same array and bound instance, while advancing the cursor
by the precise length of the prefix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInvalidComposition
open Objects Objects.Temporal TemporalInvalid
open Values (Text)
open GeneratorMeta (V key num str)
open IntrinsicOwn (Reads HasSlot)
open TemporalWorld
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u : World S}
  {r : TemporalInvalid.Realm} {s : Site} {strict : Bool}
  {p : TemporalInvalid.Program} {v : V} {i j a : ObjectId} {x : Text}

variable {n : Nat} {xs ys : List Row} {row : Row}

def each (strict : Bool) (r : TemporalInvalid.Realm) (p : TemporalInvalid.Program)
    (i a : ObjectId) : Nat → List Row → Code S Unit
  | _,[] => .done ()
  | n,head::rest =>
    seq (readRow p a n head) (seq (trials strict r p.site i head.arg p.attempts)
      (each strict r p i a (n+1) rest))

theorem each_iff : Runs sys (each strict r p i a n xs) w () t ↔
    ForEach strict r p i a w n xs t := by
  induction xs generalizing w n with
  | nil => exact ⟨fun run => by cases run; exact .done,fun ok => by cases ok; exact .done⟩
  | cons head rest ih =>
    rw [each,seq_iff]
    constructor
    · rintro ⟨_,read,tail⟩
      obtain ⟨_,hit,parts,shape,rfl⟩ := row_iff.mp read
      obtain ⟨_,calls,more⟩ := seq_iff.mp tail
      exact .step hit parts shape (trials_iff.mp calls) (ih.mp more)
    · intro ok
      cases ok with
      | step hit parts shape calls more =>
        exact ⟨_,row_iff.mpr ⟨_,hit,parts,shape,rfl⟩,
          seq_iff.mpr ⟨_,trials_iff.mpr calls,ih.mpr more⟩⟩

theorem each_trace : Trace (each strict r p i a n xs) w () t ↔
    ForEach strict r p i a w n xs t := trace_iff.trans each_iff

theorem each_step :
    Trace (each strict r p i a n (row::xs)) w () t ↔
      Trace (readRow p a n row) w () w ∧
      ∃ mid, Trace (trials strict r p.site i row.arg p.attempts) w () mid ∧
        Trace (each strict r p i a (n+1) xs) mid () t := by
  rw [each_trace,trace_iff,row_iff]
  constructor
  · intro run
    cases run with
    | step hit parts shape calls more =>
      exact ⟨⟨_,hit,parts,shape,rfl⟩,_,trials_trace.mpr calls,each_trace.mpr more⟩
  · rintro ⟨⟨_,hit,parts,shape,_⟩,_,calls,more⟩
    exact .step hit parts shape (trials_trace.mp calls) (each_trace.mp more)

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
    · rintro ⟨read,_,tried,rest⟩
      obtain ⟨_,prefixRun,suffixRun⟩ := ih.mp rest
      exact ⟨_,each_step.mpr ⟨read,_,tried,prefixRun⟩,suffixRun⟩
    · rintro ⟨_,first,last⟩
      obtain ⟨read,_,tried,tail⟩ := each_step.mp first
      exact ⟨read,_,tried,ih.mpr ⟨_,tail,last⟩⟩

theorem each_preserves (ok : ForEach strict r p i a w n xs t) : w.extendsHeap t := by
  induction ok with
  | done => exact World.unchanged _
  | step _ _ _ calls _ ih => exact World.append (trials_preserve calls) ih

end JsProof.Test262.TemporalInvalidComposition
