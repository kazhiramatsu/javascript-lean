import FlowTemporalStringLoopPrefix

/-!
The terminal pull reads length even on empty input. The callback
relation can be supplied by any profile, including state-changing calls
and assertions which catch the expected error.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringLoop
open Objects Objects.Temporal
open Values (Text)
open TemporalInvalidComposition (array array_iff array_preserves read_step test_step)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff slot)
open TemporalOffset (Walk ArrayLiteral)
open GeneratorMeta (num)
open Flow (Runs)
variable {S : Type} {w t u v : World S} {r : TemporalInvalid.Realm} {sys : Machine S}
  {a : ObjectId} {i n : Nat} {x : Text} {xs ys : List Text} {f : Text → Code S Unit}
  {step : TemporalOffset.Step S}

def walk (f : Text → Code S Unit) (a n i : Nat) (xs : List Text) : Code S Unit :=
  seq (prefixRun f a n i xs) (seq (lengthAt a n) (ensure (decide (i + xs.length = n))))

theorem walk_end : Runs sys (walk f a n i xs) w () t ↔
    Runs sys (prefixRun f a n i xs) w () t ∧
      IntrinsicOwn.Reads t.heap a Assign.lengthKey (num n) ∧ i + xs.length = n := by
  rw [walk,seq_iff]
  constructor
  · rintro ⟨_,run,last⟩
    obtain ⟨len,check⟩ := read_step.mp last
    obtain ⟨ok,rfl⟩ := ensure_iff.mp check
    exact ⟨run,len,of_decide_eq_true ok⟩
  · rintro ⟨run,len,ok⟩
    exact ⟨_,run,read_step.mpr ⟨len,ensure_iff.mpr ⟨decide_eq_true ok,rfl⟩⟩⟩

theorem walk_append : Trace (walk f a n i (xs ++ ys)) w () t ↔
    ∃ u, Trace (prefixRun f a n i xs) w () u ∧ Trace (walk f a n (i+xs.length) ys) u () t := by
  rw [trace_iff,walk_end,← trace_iff,prefix_append,List.length_append,← Nat.add_assoc]
  constructor
  · rintro ⟨⟨_,left,right⟩,len,eq⟩
    exact ⟨_,left,trace_iff.mpr (walk_end.mpr ⟨trace_iff.mp right,len,eq⟩)⟩
  · rintro ⟨_,left,right⟩
    obtain ⟨run,len,eq⟩ := walk_end.mp (trace_iff.mp right)
    exact ⟨⟨_,left,trace_iff.mpr run⟩,len,eq⟩

theorem walk_iff (implements : ∀ {x w t}, Runs sys (f x) w () t ↔ step x w t) :
    Runs sys (walk f a n i xs) w () t ↔ Walk step a n w i xs t := by
  induction xs generalizing i w with
  | nil =>
    rw [walk_end,List.length_nil,Nat.add_zero]
    constructor
    · rintro ⟨done,len,rfl⟩
      cases done
      exact .done len
    · intro h; cases h with | done len => exact ⟨.done,len,rfl⟩
  | cons x xs ih =>
    have advance : i + (x::xs).length = i+1+xs.length := by
      rw [List.length_cons,Nat.add_assoc,Nat.add_comm 1]
    rw [walk_end,prefixRun,seq_iff,advance]
    constructor
    · rintro ⟨⟨_,got,rest⟩,last,ok⟩
      obtain ⟨len,lt,hit,rfl⟩ := pull_iff.mp got
      obtain ⟨_,first,tail⟩ := seq_iff.mp rest
      exact .more len lt hit (implements.mp first) (ih.mp (walk_end.mpr ⟨tail,last,ok⟩))
    · intro h
      cases h with
      | more len lt hit first tail =>
        obtain ⟨run,last,ok⟩ := walk_end.mp (ih.mpr tail)
        exact ⟨⟨_,pull_iff.mpr ⟨len,lt,hit,rfl⟩,seq_iff.mpr ⟨_,implements.mpr first,run⟩⟩,last,ok⟩

def loop (r : TemporalInvalid.Realm) (f : Text → Code S Unit) (xs : List Text) : Code S Unit :=
  (array r (xs.map TemporalInvalid.Row.single)).bind fun a => walk f a xs.length 0 xs

theorem loop_iff (implements : ∀ {x w t}, Runs sys (f x) w () t ↔ step x w t) :
    Runs sys (loop r f xs) w () t ↔
      ∃ a u, ArrayLiteral r w xs a u ∧ Walk step a xs.length u 0 xs t := by
  rw [loop,Runs.bind_iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr array_iff (walk_iff implements)

theorem walk_preserves (pres : ∀ {x w t}, step x w t → w.extendsHeap t)
    (ok : Walk step a n w i xs t) : w.extendsHeap t := by
  induction ok with
  | done => exact World.unchanged _
  | more _ _ _ ran _ ih => exact World.append (pres ran) ih

end JsProof.Test262.TemporalStringLoop
