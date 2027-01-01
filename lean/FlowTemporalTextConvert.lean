import FlowTemporalTextCopies

/-!
Keep copies used by a comparison distinct from the result of a
constructor. Returning a Boolean or comparison sign retains the heap.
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

def convert (strict : Bool) (r : TemporalInvalid.Realm) (v : ISO.Reading) :
    Action → Option ISO.Reading → Code S Unit
  | .fromString _,none => .done ()
  | .selfCompare _,none => compareValues r v v
  | .both f,some b => compareTwice strict r f v b
  | .member ..,_ | .localEquals ..,_ => freshValue r v
  | _,_ => .blocked "receiver does not match the Temporal operation"

variable {act : Action} {answer : ISO.Result}

theorem convert_iff : Runs sys (convert strict r v act b) w () t ↔ Converted strict r w v act b t := by
  constructor
  · intro ran
    cases act with
    | fromString => cases b <;> cases ran; exact .fromString
    | selfCompare =>
      cases b with
      | some => cases ran
      | none =>
        obtain ⟨_,x,y,_⟩ := compare_iff.mp ran
        exact .selfCompare x y
    | both => cases b with
      | none => cases ran
      | some => exact compare_twice_iff.mp ran
    | member => exact .member (fresh_iff.mp ran)
    | localEquals => exact .localEquals (fresh_iff.mp ran)
  · intro h
    cases h with
    | fromString => exact .done
    | selfCompare x y =>
      exact compare_iff.mpr ⟨_,x,y,ISO.comparison_iff.mpr ⟨rfl,rfl⟩⟩
    | both x y left read a b right =>
      exact compare_twice_iff.mpr (.both x y left read a b right)
    | member h | localEquals h => exact fresh_iff.mpr h

theorem convert_preserves (h : Converted strict r w v act b t) : w.extendsHeap t := by
  cases h with
  | fromString => exact World.unchanged _
  | selfCompare x y => exact World.append (fresh_preserves x) (fresh_preserves y)
  | both x y _ _ a b _ =>
    exact World.append (World.append (fresh_preserves x) (fresh_preserves y))
      (World.append (fresh_preserves a) (fresh_preserves b))
  | member x | localEquals x => exact fresh_preserves x

def finish (r : TemporalInvalid.Realm) : ISO.Result → Code S Unit
  | .value x => freshValue r x
  | .equality _ => .done ()
  | .comparison n => ensure (decide (n = -1 ∨ n = 0 ∨ n = 1))

theorem finish_iff : Runs sys (finish r answer) w () t ↔ Returned r w answer t := by
  constructor
  · intro ran
    cases answer with
    | value => exact .value (fresh_iff.mp ran)
    | equality => cases ran; exact .primitive
    | comparison =>
      obtain ⟨hit,rfl⟩ := ensure_iff.mp ran
      exact .sign (of_decide_eq_true hit)
  · intro h
    cases h with
    | value h => exact fresh_iff.mpr h
    | primitive => exact .done
    | sign h => exact ensure_iff.mpr ⟨decide_eq_true h,rfl⟩

theorem finish_preserves (done : Returned r w answer t) : w.extendsHeap t := by
  cases done with
  | value x => exact fresh_preserves x
  | primitive | sign => exact World.unchanged _

end JsProof.Test262.TemporalTextComposition
