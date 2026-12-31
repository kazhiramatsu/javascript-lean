import Test262TemporalCalendarChangeCall
import Test262TemporalHelpers

/-!
Read the ISO identifier from a literal or a const, then bind the fresh result.
Compare the fields of the actual returned object with the helper arguments.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarChange
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready)
open TemporalTypes (TypeErrorInfo)
open TemporalPartial (Home)
open Objects.Temporal.CalendarChange (Decision Resolve receives carries convert)
open TemporalRelations (Definition Source)
variable {S : Type} {base w t u v : World S} {r : Realm} {f g : Family} {e : TypeErrorInfo}
  {i j a : ObjectId} {strict : Bool}

open TemporalDay (bound Initialized Pending)
open TopLevel (Env)

structure Expected where
  name : String
  helper : TemporalHelpers.Helper
  fields : List Literal
  indirect : Bool
  distinct : Bool
  deriving Lean.ToExpr

def extra : Option Expected → List Key
  | none => []
  | some a => [key "calendar",key a.name]

def test (f : Family) (src : Source) : Option Expected → Bool
  | none => true
  | some a => (TemporalPartial.extract f src).any
      fun stamp => TemporalHelpers.check stamp.payload a.helper a.fields

def iso : V := .primitive (.text ISO.isoId)

def Exam (a : Expected) (env : Env) (strict : Bool) (i j : ObjectId) (t : World S) :=
  (a.indirect = true → env.read (.script strict) (key "calendar") = some iso) ∧
  (a.distinct = true → i ≠ j) ∧
  env.read (.script strict) (key a.name) = some (.object j) ∧
  ∃ x, t.internal j = some x ∧ TemporalHelpers.Matches x a.helper a.fields

inductive Finish (strict : Bool) (r : Realm) (e : TypeErrorInfo) (f : Family) (i : ObjectId)
    (env : Env) (w : World S) : Option Expected → World S → Prop
  | error {u t : World S} : Refused strict r e f i [] w u → Refused strict r e f i [.undef] u t →
      Finish strict r e f i env w none t
  | success {a : Expected} {b c : Env} {j : ObjectId} {t : World S} : Initialized (.script strict) env (key "calendar") iso b →
      (a.indirect = true → b.read (.script strict) (key "calendar") = some iso) →
      Copy strict r f w i [iso] j t →
      Initialized (.script strict) b (key a.name) (.object j) c →
      c.target = env.target → Exam a c strict i j t →
      Finish strict r e f i env w (some a) t

theorem finish (strict : Bool) (h : Live r e f w) {src : Source}
    (made : TemporalPartial.Constructed strict r base f src i w)
    (ok : receives f = true) {env : Env} {a : Option Expected}
    (pending : Pending env (extra a)) (checks : test f src a = true) :
    ∃ t, Finish strict r e f i env w a t ∧ w.extendsHeap t := by
  cases a with
  | none =>
    obtain ⟨u,first⟩ := refused strict h made.ready ok (args := []) (fun _ _ => rfl)
    obtain ⟨t,second⟩ := refused strict (h.more first.frame) (made.ready.preserved first.frame)
      ok (args := [.undef]) (fun _ _ => rfl)
    exact ⟨_,.error first second,World.append first.frame second.frame⟩
  | some a =>
    obtain ⟨b,cal,rest⟩ := TemporalDay.Pending.start (.script strict)
      (k := key "calendar") (ks := [key a.name]) pending iso
    obtain ⟨j,t,out⟩ := copy strict h made.ready ok (args := [iso])
      (fun resolve resolved => CalendarChange.mandatory resolve _ resolved)
    obtain ⟨c,result,_⟩ := rest.start (.script strict) (.object j)
    obtain ⟨x,ex,_,_,_,_,alloc⟩ := made.reads
    obtain ⟨_,_,_,_,_,same⟩ := out.preserve
    rw [test,ex,Option.any_some] at checks
    exact ⟨_,.success cal (fun _ => (cal.now.read _).1) out result
      (result.target.trans cal.target) ⟨fun _ => ((result.keeps cal.now).read _).1,
        fun _ => out.fresh,(result.now.read _).1,_,same.trans alloc.2.2.2.2.1,
        TemporalHelpers.matches_check checks⟩,out.frame⟩

end JsProof.Test262.TemporalCalendarChange
