import FlowTemporalFutureWalk

/-!
Only the suffix tests exhaustion. Appending a second list keeps both
the original array identity and the current cursor index.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFutureComposition
open Objects Objects.Temporal TemporalFuture
open TemporalInvalid (Realm Ready text)
open GeneratorMeta (V key ascii)
open Values (Text Number)
open TemporalConstruct (Input Literal)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff bind_iff
  checkAt checkAt_iff path path_iff binding binding_iff)
open TemporalInvalidComposition (test_step)
open Flow (Runs)
variable {S : Type} {w t u z h : World S} {r : Realm} {p : TemporalFuture.Program}
  {strict : Bool} {sys : Machine S} {i j k n m : Nat} {global : Object}
  {x : Text} {args : List V} {f : Family} {v : Payload} {env : CalendarId.Host}


variable {body : V → Code S Unit} {xs ys : List V}

def segment (body : V → Code S Unit) (i n : Nat) : Nat → List V → Code S Unit
  | _,[] => .done ()
  | k,v::vs => seq (visit body i n k v) (segment body i n (k+1) vs)

theorem split_at :
    Runs sys (walk body i n k (xs ++ ys)) w () t ↔
      ∃ u, Runs sys (segment body i n k xs) w () u ∧
        Runs sys (walk body i n (k+xs.length) ys) u () t := by
  induction xs generalizing k w with
  | nil =>
    rw [List.nil_append,List.length_nil,Nat.add_zero]
    exact ⟨fun h => ⟨_,.done,h⟩,fun ⟨_,done,tail⟩ => by cases done; exact tail⟩
  | cons x xs ih =>
    rw [List.cons_append,walk,seq_iff,segment,List.length_cons,← Nat.add_assoc,Nat.add_right_comm k]
    constructor
    · rintro ⟨_,first,later⟩
      obtain ⟨_,middle,last⟩ := ih.mp later
      exact ⟨_,seq_iff.mpr ⟨_,first,middle⟩,last⟩
    · rintro ⟨_,earlier,last⟩
      obtain ⟨_,first,middle⟩ := seq_iff.mp earlier
      exact ⟨_,first,ih.mpr ⟨_,middle,last⟩⟩

theorem walk_append :
    Trace (walk body i n k (xs ++ ys)) w () t ↔
      ∃ u, Trace (segment body i n k xs) w () u ∧
        Trace (walk body i n (k+xs.length) ys) u () t := by
  rw [trace_iff,split_at]
  exact exists_congr fun _ => and_congr trace_iff.symm trace_iff.symm

end JsProof.Test262.TemporalFutureComposition
