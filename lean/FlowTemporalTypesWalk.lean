import FlowTemporalTypesInvoke
import FlowSeries

/-!
Repeat the assertions against one value, preserving their exact heap
boundary. For every turn read length before the index, then pass the
actual element to the attempts. Even an exhausted iterator requires a
final length read and an exact end position.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTypesComposition
open Objects Objects.Temporal TemporalWorld TemporalTypes
open TemporalInvalid (Site Realm Ready)
open GeneratorMeta (V key ascii)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u v z : World S}
  {r : TemporalInvalid.Realm} {s : Site} {e : TypeErrorInfo} {strict present : Bool}
  {p : TemporalTypes.Program} {x : V} {i j : ObjectId} {a : Attempt}
  {form : Form} {out : Stage} {args : List V} {xs ys : Bag}

variable {as bs : List Attempt} {vs : List V} {pos n arr : Nat}

def trials (strict : Bool) (r : TemporalInvalid.Realm) (e : TypeErrorInfo)
    (s : Site) (i : ObjectId) (x : V) : List Attempt → Code S Unit :=
  Flow.Series.compile (attempt strict true r e s i x)

theorem trials_iff :
    Runs sys (trials strict r e s i x as) w () t ↔ TemporalTypes.Calls strict r e s i x as w t := by
  unfold trials
  induction as generalizing w with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .nil,fun ran => by cases ran; rfl⟩
  | cons a as ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,first,last⟩
      exact .more (attempt_iff.mp first) (ih.mp last)
    · intro ran
      cases ran with
      | more first last => exact ⟨_,attempt_iff.mpr first,ih.mpr last⟩

theorem trials_append : Trace (trials strict r e s i x (as ++ bs)) w () t ↔
    ∃ mid, Trace (trials strict r e s i x as) w () mid ∧
      Trace (trials strict r e s i x bs) mid () t :=
  Flow.Series.trace_append

def omittedFirst (strict : Bool) (r : TemporalInvalid.Realm) (e : TypeErrorInfo)
    (p : TemporalTypes.Program) (i : ObjectId) : Code S Unit :=
  if p.missing then attempt strict false r e p.site i .undef omitted else .done ()

theorem omitted_iff : Runs sys (omittedFirst strict r e p i) w () t ↔
    Initial strict r e p i w t := by
  rw [omittedFirst,Initial]
  cases p.missing with
  | true => exact attempt_iff
  | false => exact Runs.done_iff.trans ⟨And.right,fun eq => ⟨rfl,eq⟩⟩

open Assign (indexKey lengthKey)
open TemporalInvalidComposition (test_step)

def loop (strict : Bool) (r : TemporalInvalid.Realm) (e : TypeErrorInfo)
    (p : TemporalTypes.Program) (i arr : ObjectId) (n : Nat) : Nat → List V → Code S Unit
  | pos,[] =>
    seq (slot arr lengthKey (.primitive (.number (.ofNat n)))) (ensure (decide (pos = n)))
  | pos,x::xs =>
    seq (slot arr lengthKey (.primitive (.number (.ofNat n))))
      (seq (ensure (decide (pos < n))) ((load arr (indexKey pos)).bind fun actual =>
        seq (ensure (decide (actual = x))) (seq (trials strict r e p.site i actual p.attempts)
          (loop strict r e p i arr n (pos+1) xs))))

theorem loop_iff : Runs sys (loop strict r e p i arr n pos vs) w () t ↔
    Walk (iteration strict r e p i) arr n w pos vs t := by
  induction vs generalizing w pos with
  | nil =>
    rw [loop,seq_iff]
    constructor
    · rintro ⟨_,first,last⟩
      obtain ⟨len,rfl⟩ := checked_iff.mp first
      obtain ⟨ok,rfl⟩ := ensure_iff.mp last
      cases of_decide_eq_true ok
      exact .done len
    · intro run
      cases run with
      | done len => exact ⟨_,checked_iff.mpr ⟨len,rfl⟩,ensure_iff.mpr ⟨decide_eq_true rfl,rfl⟩⟩
  | cons x vs ih =>
    rw [loop,seq_iff]
    constructor
    · rintro ⟨_,first,tail⟩
      obtain ⟨len,rfl⟩ := checked_iff.mp first
      obtain ⟨bound,more⟩ := test_step.mp tail
      obtain ⟨_,_,actual,test⟩ := Runs.bind_iff.mp more
      obtain ⟨seen,rfl⟩ := load_iff.mp actual
      obtain ⟨ok,body⟩ := test_step.mp test
      cases of_decide_eq_true ok
      obtain ⟨_,actions,last⟩ := seq_iff.mp body
      exact .more len (of_decide_eq_true bound) seen (trials_iff.mp actions) (ih.mp last)
    · intro run
      cases run with
      | more len bound seen actions last =>
        exact ⟨_,checked_iff.mpr ⟨len,rfl⟩,test_step.mpr ⟨decide_eq_true bound,Runs.bind_iff.mpr
          ⟨_,_,load_iff.mpr ⟨seen,rfl⟩,test_step.mpr ⟨decide_eq_true rfl,
            seq_iff.mpr ⟨_,trials_iff.mpr actions,ih.mpr last⟩⟩⟩⟩⟩

theorem exhausted (run : Trace (loop strict r e p i arr n pos vs) w () t) :
    pos + vs.length = n ∧ IntrinsicOwn.Reads t.heap arr lengthKey (.primitive (.number (.ofNat n))) := by
  have walked := loop_iff.mp (trace_iff.mp run)
  clear run
  induction walked with
  | done len => exact ⟨rfl,len⟩
  | @more _ _ _ pos _ xs _ _ _ _ _ ih =>
    rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm]
    exact ih

end JsProof.Test262.TemporalTypesComposition
