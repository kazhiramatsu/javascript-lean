import Test262TemporalFieldEventsCall

/-!
Replay the entire sequence of extra factory calls. Each inline
constructor gets its own identity. Every conversion starts its
observation with an empty log and runs just the options suffix.
The new result is allocated after any temporary input object.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFieldEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalLex (Reader take word string endTest)
open TemporalInvalid (Realm Site Live Ready New MemberLookup Enters)
open TemporalBagEvents (Bag Scalar Events Hint Steps Reads events verify results checkLog log_eq)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Part TypeErrorInfo Global Caught)
open Rounding (Civil)

variable {S : Type} {w u m t : World S} {r : Realm} {e : TypeErrorInfo} {f : Family}
  {p : Program} {q : Extra} {qs : List Extra} {y : Payload}

inductive Supplied (r : Realm) (f : Family) (w : World S) :
    Extra → Payload → World S → Prop where
  | string {s v} : ISO.Parsed f s ⟨v,.utc⟩ → Supplied r f w (.parsed s) v w
  | existing {i : Input} {v y j u} : New r w i j u → u.internal j = some v →
      Copied f v y → Supplied r f w (.clone i) y u

theorem supply (r : Realm) (w : World S) (ok : Source f q y) :
    ∃ u, Supplied r f w q y u ∧ w.extendsHeap u := by
  cases ok with
  | string valid => exact ⟨_,.string valid,World.unchanged _⟩
  | @existing i v _ hit valid cp =>
    obtain ⟨j,u,make,state⟩ := w.created r.prototype (v := v) valid.2.2.2
    exact ⟨_,.existing ⟨v,hit,valid,make,state⟩ state.2.2.2.1 cp,state.2.2.2.2.2.2⟩

inductive Sequence (strict : Bool) (r : Realm) (p : Program) :
    World S → List Extra → World S → Prop where
  | nil {w : World S} : Sequence strict r p w [] w
  | more {w u m t : World S} {q : Extra} {qs : List Extra} {y : Payload} {j plan vals} :
      p.update = false → TemporalBuiltin.Resolved strict w.heap r.root r.fn p.site.target →
      r.calls r.fn = true → Supplied r p.family w q y u →
      Options.readOrder .factory p.family = some plan →
      TemporalBagEvents.run p.options (TemporalDisplayEvents.reads plan) [] = some (vals,p.later) →
      Fresh r y u j m → Sequence strict r p m qs t → Sequence strict r p w (q::qs) t

theorem sequence (strict : Bool) (live : Global r e p.site w)
    (opts : Settings p.family p.update p.options p.later)
    (only : qs = [] ∨ p.update = false)
    (ok : ∀ x, x ∈ qs → ∃ y, Source p.family x y) :
    ∃ t, Sequence strict r p w qs t ∧ w.extendsHeap t := by
  induction qs generalizing w with
  | nil => exact ⟨_,.nil,World.unchanged _⟩
  | cons q qs ih =>
    have factory : p.update = false := only.resolve_left (by intro h; cases h)
    obtain ⟨y,good⟩ := ok q (.head _)
    obtain ⟨u,provides,wu⟩ := supply r w good
    obtain ⟨j,m,make,state⟩ := u.created r.prototype (v := y) good.valid.2
    have wm := World.append wu state.2.2.2.2.2.2
    obtain ⟨t,tail,mt⟩ := ih (live.preserved wm) (.inr factory) (fun x hit => ok x (.tail _ hit))
    obtain ⟨plan,read,seen,_⟩ := opts.checked
    rw [factory] at read
    exact ⟨t,.more factory (live.site.resolved strict) live.site.callable provides read
      (seen.actual []) ⟨make,state⟩ tail,World.append wm mt⟩

end JsProof.Test262.TemporalFieldEvents
