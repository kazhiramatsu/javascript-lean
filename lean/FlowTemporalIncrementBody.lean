import FlowTemporalIncrementInvoke

/-!
The loop consumes one argument at a time. Each iteration must catch a
new exception before continuing. Every split of the argument list cuts
the trace at the same world as separate executions of its two parts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalIncrementComposition
open Objects Objects.Temporal TemporalIncrement
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalOptions (Clean fieldKey)
open Values (Number Text)
open GeneratorMeta (V key)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff deterministic)
open Flow (Runs)
variable {S A : Type} {sys : Machine S} {w t u h : World S} {r : Realm}
  {i j d : ObjectId} {p : TemporalIncrement.Program} {l : Layout} {f : Options.Field}
  {v : Objects.Value} {x : Number} {s : Text} {e : TemporalIncrement.Expr}
  {strict : Bool} {global : Object} {ids : Ids} {xs ys : List TemporalIncrement.Expr}


def body (strict : Bool) (global : Object) (r : Realm) (p : TemporalIncrement.Program)
    (ids : Ids) : List TemporalIncrement.Expr → Code S Unit
  | [] => .done ()
  | e :: xs => seq (invoke strict global r p ids e) (body strict global r p ids xs)

theorem body_iff (pre : Context r w p ids) :
    Runs sys (body strict global r p ids xs) w () t ↔ Body strict r p ids w xs t := by
  induction xs generalizing w with
  | nil =>
    exact ⟨(fun ok => by cases ok; exact .done),fun ok => by cases ok; exact .done⟩
  | cons e xs ih =>
    rw [body,seq_iff]
    constructor
    · rintro ⟨u,run,tail⟩
      have step := (invoke_iff pre).mp run
      have ext := invoke_frame pre step
      exact .more step ext ((ih (pre.preserved ext)).mp tail)
    · intro ok
      cases ok with
      | more step ext rest =>
        exact ⟨_,(invoke_iff pre).mpr step,(ih (pre.preserved ext)).mpr rest⟩

theorem body_frame (pre : Context r w p ids)
    (run : Runs sys (body strict global r p ids xs) w () t) :
    w.extendsHeap t ∧ Context r t p ids := by
  have steps := (body_iff pre).mp run
  suffices ext : w.extendsHeap t from ⟨ext, pre.preserved ext⟩
  clear run pre
  induction steps with
  | done => exact World.unchanged _
  | more _ e _ ih => exact World.append e ih

theorem append_runs :
    Runs sys (body strict global r p ids (xs ++ ys)) w () t ↔
    ∃ u, Runs sys (body strict global r p ids xs) w () u ∧
      Runs sys (body strict global r p ids ys) u () t := by
  induction xs generalizing w with
  | nil =>
    constructor
    · exact fun run => ⟨w,.done,run⟩
    · rintro ⟨u,empty,tail⟩
      cases empty
      exact tail
  | cons e xs ih =>
    rw [List.cons_append,body,seq_iff]
    constructor
    · rintro ⟨v,step,run⟩
      obtain ⟨u,prior,after⟩ := ih.mp run
      exact ⟨u,seq_iff.mpr ⟨v,step,prior⟩,after⟩
    · rintro ⟨u,prior,after⟩
      obtain ⟨v,step,mid⟩ := seq_iff.mp prior
      exact ⟨v,step,ih.mpr ⟨u,mid,after⟩⟩

theorem append :
    Trace (body strict global r p ids (xs ++ ys)) w () t ↔
    ∃ u, Trace (body strict global r p ids xs) w () u ∧
      Trace (body strict global r p ids ys) u () t := by
  rw [TemporalWorld.trace_iff,append_runs]
  exact exists_congr fun _ =>
    and_congr TemporalWorld.trace_iff.symm TemporalWorld.trace_iff.symm

theorem rejects (strict : Bool) (global : Object) (pre : Context r w p ids) (ok : Checked p) :
    (∃ t, Trace (body strict global r p ids xs) w () t) ↔ xs.all fails = true := by
  rw [← TemporalIncrement.trace_iff strict pre ok]
  exact exists_congr fun _ => TemporalWorld.trace_iff.trans (body_iff pre)

end JsProof.Test262.TemporalIncrementComposition
