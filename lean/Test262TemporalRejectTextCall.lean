import Test262TemporalRejectTextSyntax

/-!
All comparisons include evaluation of the other operand. The
invalid duration case reaches the conversion only after the method's
receiver has passed its internal-slot check.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRejectText
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Fixture Row Attempt Live Ready Caught Shared Loaded)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word arrow family string)
open TemporalInvalid (Invoked Setup Built text)
open TemporalRejectStrings (Bound beginCall)
open RejectText (duration long repeated numeral)

variable {S : Type} {r : Realm} {w : World S} {i : ObjectId} {s : Site} {b : Option Fixture}

def convert (r : Realm) (s : Site) (x : Text) (w : World S) (env : CalendarId.Host)
    (k : Site → Text → World S → TemporalInvalid.ResultOf S) :=
  if mayConvert s x env then k s x w else TemporalInvalid.raiseRange r w

structure Call (strict : Bool) (r : Realm) (s : Site) (i : ObjectId)
    (e : Entry) (w t : World S) : Prop where
  resolved : TemporalBuiltin.Resolved strict w.heap r.root r.fn s.target
  callable : r.calls r.fn = true
  origin : Origin e.arg
  effects : ∃ u, Invoked r s i e.arg.value w e.action u ∧
    (∀ env k, convert r s e.arg.value u env k = TemporalInvalid.raiseRange r u) ∧ Caught r u t

theorem call (strict : Bool) {e : Entry} (live : Live r s w) (shared : Shared r w s b i)
    (admitted : e.action.admitted s b = true) (ok : e.arg.checked s = true) :
    ∃ t, Call strict r s i e w t ∧ w.extendsHeap t := by
  obtain ⟨origin,bad⟩ := excluded ok
  obtain ⟨u,run,kept⟩ := TemporalInvalid.invoked e.arg.value live shared admitted
  obtain ⟨v,caught,later⟩ := TemporalInvalid.caught (live.preserved kept)
  refine ⟨v,⟨live.resolved strict,live.callable,origin,u,run,?_,caught⟩,World.append kept later⟩
  intro env k
  rw [convert,bad env]
  rfl

inductive Calls (strict : Bool) (r : Realm) (s : Site) (i : ObjectId) :
    World S → List Entry → World S → Prop where
  | done {start} : Calls strict r s i start [] start
  | next {start mid out e rest} : Call strict r s i e start mid →
      Calls strict r s i mid rest out → Calls strict r s i start (e::rest) out

theorem calls (strict : Bool) {xs : List Entry} (live : Live r s w) (shared : Shared r w s b i)
    (ok : xs.all (fun e => e.action.admitted s b && e.arg.checked s) = true) :
    ∃ t, Calls strict r s i w xs t ∧ w.extendsHeap t := by
  induction xs generalizing w with
  | nil => exact ⟨_,.done,World.unchanged _⟩
  | cons e xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨u,one,pres⟩ := call (e := e) strict live shared ok.1.1 ok.1.2
    obtain ⟨t,rest,kept⟩ := ih (live.preserved pres) (shared.preserved pres) ok.2
    exact ⟨t,.next one rest,World.append pres kept⟩

end JsProof.Test262.TemporalRejectText
