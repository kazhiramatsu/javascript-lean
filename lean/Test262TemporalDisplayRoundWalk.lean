import Test262TemporalDisplayRoundRead

/-!
Prove all comparisons in source order. For shorthand properties, read
the iterator length and next element and bind the loop variable before
creating the options object.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplayRound
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Live Ready Caught)
open TemporalLex (take Reader word string arrow)
open TemporalPrecision (Entries Bag Pristine Seen)
open TemporalStringPrecision (Query Saved Observed Bound bound site)
open Objects.Temporal.Options (Field Measure Step)
open Objects.Temporal.DisplayRound
open TemporalDisplayPlural (Built build str)
open TemporalDisplayUnits (Context)
open TemporalTypes (Available)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open GeneratorMeta (key V ascii)
open Rounding (Mode)
variable {v : Payload} {s x y : Text} {xs : List Text} {f : Family}
variable {S : Type} {r : Realm} {fn i j k m a : ObjectId} {w t z h : World S}
variable {strict : Bool} {b : Bag} {n : Nat} {mode : Mode}

variable {l : Labels} {rows : List Row} {body : Body}

def Declared (strict : Bool) : Labels → Prop
  | none => True
  | some (a,b) => Bound strict "roundedDown" (str a) ∧ Bound strict "roundedUp" (str b)

inductive Calls (r : Realm) (fn : ObjectId) (v : Payload) (i : ObjectId) (l : Labels) :
    World S → List Row → World S → Prop where
  | done {w : World S} : Calls r fn v i l w [] w
  | next {w h z : World S} {row : Row} {rows : List Row} {s : Option Text} : wanted l row.2 = some s → Invocation r fn v i ⟨row.1,s⟩ w h →
      Calls r fn v i l h rows z → Calls r fn v i l w (row::rows) z

theorem calls (ctx : Context r fn v i w) (ok : rows.all (test v l) = true) :
    ∃ z, Calls r fn v i l w rows z ∧ w.extendsHeap z := by
  induction rows generalizing w with
  | nil => exact ⟨_,.done,World.unchanged _⟩
  | cons row rows ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    unfold test at first
    cases read : wanted l row.2 with
    | none => rw [read] at first; cases first
    | some s =>
      rw [read] at first
      obtain ⟨h,one,wh⟩ := invoke (q := ⟨row.1,s⟩) ctx first
      obtain ⟨z,more,hz⟩ := ih (ctx.keep wh) rest
      exact ⟨z,.next read one more,World.append wh hz⟩

def Action (strict : Bool) (r : Realm) (fn : ObjectId) (v : Payload) (i : ObjectId)
    (d : V) (s : Text) (val : V) (w t : World S) :=
  Bound strict "roundingMode" val ∧ Invocation r fn v i (argument d val s) w t

def Executed (strict : Bool) (r : Realm) (fn : ObjectId) (v : Payload) (i : ObjectId)
    (w z : World S) : Body → Prop
  | .calls l rows => Declared strict l ∧ Calls r fn v i l w rows z
  | .loop names d s => ∃ a t, TemporalTypes.Literal r w (names.map str) a t ∧
      TemporalTypes.Walk (Action strict r fn v i d s) a (names.map str).length t 0 (names.map str) z

theorem execute (strict : Bool) (ctx : Context r fn v i w) (ok : Body.good v body = true) :
    ∃ z, Executed strict r fn v i w z body ∧ w.extendsHeap z := by
  cases body with
  | calls l rows =>
    obtain ⟨z,run,wz⟩ := calls (rows := rows) (l := l) ctx (Bool.and_eq_true_iff.mp ok).2
    refine ⟨z,⟨?_,run⟩,wz⟩
    cases l
    · trivial
    · exact ⟨bound _ _ _,bound _ _ _⟩
  | loop names d s =>
    rw [Body.good,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨a,t,lit,data,wt⟩ := TemporalTypes.literal r w ok.1.2
    have start := ctx.keep wt
    have go : ∀ x h, t.extendsHeap h → Call.check v (argument d x s) = true →
        ∃ z, Action strict r fn v i d s x h z ∧ h.extendsHeap z := by
      intro x h th good
      obtain ⟨z,run,hz⟩ := invoke (start.keep th) good
      exact ⟨z,⟨bound _ _ _,run⟩,hz⟩
    obtain ⟨z,walk,tz⟩ := TemporalTypes.walk (Action strict r fn v i d s)
      (fun x => Call.check v (argument d x s)) data go ok.2
    exact ⟨z,⟨a,t,lit,walk⟩,World.append wt tz⟩

end JsProof.Test262.TemporalDisplayRound
