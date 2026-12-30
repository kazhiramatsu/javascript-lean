import ObjectTemporalRejectStringsRange
import Test262TemporalInvalid
import Test262TemporalInfinityLex

/-!
Conversion starts after resolving the native operation, evaluating all
operands, and checking the required receiver slots. There is no call to
a successful continuation on any admissible host. The thrown value
is a fresh object with the correct inherited constructor.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRejectStrings
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Fixture Row Attempt Live Ready Caught Shared Loaded)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word arrow family string)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInfinity.lexAll

structure Program extends TemporalInvalid.Program where
  callback : Bool
  deriving Repr, Lean.ToExpr

def allowed (s : Site) :=
  match s.family,s.op with
  | .duration,_ => false
  | _,.fromString | _,.compare | _,.equals | _,.since | _,.until => true
  | _,_ => false

def plain (f : Family) : Row → Bool
  | .single s => RejectStrings.fails f s
  | _ => false

def check (p : Program) :=
  allowed p.site && p.site.target.admitted &&
    TemporalInvalid.prepared p.site p.binding &&
    decide (p.rows.length ≤ Arrays.maxLength) && !p.rows.isEmpty && !p.attempts.isEmpty &&
    p.attempts.all (Attempt.admitted p.site p.binding) && p.rows.all (plain p.site.family)

def enter {S : Type} (r : Realm) (f : Family) (x : Text) (w : World S) (env : CalendarId.Host)
    (k : Family → Text → World S → TemporalInvalid.ResultOf S) :=
  if RejectStrings.possible env f x then k f x w else TemporalInvalid.raiseRange r w

variable {S : Type} {r : Realm} {w : World S} {s : Site} {x : Text}
  {i : ObjectId} {b : Option Fixture}

structure Thrown (r : Realm) (f : Family) (x : Text) (w u : World S) : Prop where
  refused : ∀ env, RejectStrings.possible env f x = false
  outcome : ∀ env k, enter r f x w env k = TemporalInvalid.raiseRange r w
  caught : Caught r w u

theorem throws (live : Live r s w) (bad : RejectStrings.fails s.family x = true) :
    ∃ u, Thrown r s.family x w u ∧ w.extendsHeap u := by
  obtain ⟨u,hit,kept⟩ := TemporalInvalid.caught live
  refine ⟨u,⟨RejectStrings.excluded bad,?_,hit⟩,kept⟩
  intro env k
  rw [enter,RejectStrings.excluded bad env]
  rfl

inductive Calls (strict : Bool) (r : Realm) (s : Site) (i : ObjectId) (x : Text) :
    World S → List Attempt → World S → Prop where
  | done {start} : Calls strict r s i x start [] start
  | next {start u v t test rest} :
      TemporalBuiltin.Resolved strict start.heap r.root r.fn s.target → r.calls r.fn = true →
      TemporalInvalid.Invoked r s i x start test u → Thrown r s.family x u v →
      Calls strict r s i x v rest t → Calls strict r s i x start (test::rest) t

theorem calls (strict : Bool) {xs : List Attempt} (live : Live r s w)
    (shared : Shared r w s b i) (bad : RejectStrings.fails s.family x = true)
    (ok : xs.all (Attempt.admitted s b) = true) :
    ∃ t, Calls strict r s i x w xs t ∧ w.extendsHeap t := by
  induction xs generalizing w with
  | nil => exact ⟨_,.done,World.unchanged _⟩
  | cons a xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨u,call,pres⟩ := TemporalInvalid.invoked x live shared ok.1
    obtain ⟨v,hit,more⟩ := throws (live.preserved pres) bad
    have later := World.append pres more
    obtain ⟨t,next,kept⟩ := ih (live.preserved later) (shared.preserved later) ok.2
    exact ⟨t,.next (live.resolved strict) live.callable call hit next,World.append later kept⟩

end JsProof.Test262.TemporalRejectStrings
