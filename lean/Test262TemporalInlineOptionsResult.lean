import Test262TemporalInlineOptionsAccess

/-!
A comparison returns a Number without allocating a result object. For
every other call, check the returned brand, exact payload and prototype
before proving any helper or epochNanoseconds observation.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInlineOptions
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Ready Live Fixture)
open TemporalTypes (Part Atom Stored Clean Bag)
open TemporalDefault (Expect Slot Amount)
open Constrain (Form)
open GeneratorMeta (ascii)
open TemporalTypes (scan admissible order validDuration duration)
open TemporalDefault (dateKeys patch initial)
open Constrain (finish Returned returned_iff)

variable {s : Subject} {a : Arguments} {o : Outcome} {b : Bag} {f : Family}
variable {p : Program} {z : Row} {x : Input} {v : Payload} {h : Bool}
variable {S : Type} {r : Realm} {w t u : World S} {i j n : ObjectId}
variable {func k : ObjectId} {form : Form} {fields : List Field}

def family (s : Subject) :=
  if s.site.op = .toZonedDateTime then Family.zonedDateTime else s.site.family

theorem shape (ok : Calculation s a (.fresh v)) : v.family = family s ∧ v.valid = true := by
  cases ok with
  | fromBag built => exact ⟨built.output.family,built.output.valid⟩
  | method eq done =>
    have ready := done.valid
    rw [(method eq).1] at ready
    refine ⟨ready.1.trans ?_,ready.2⟩
    rename_i x op xs src
    cases op <;> first | rfl | cases eq
  | utc _ built => exact ⟨built.family,built.valid⟩

inductive Matched : Outcome → Expected → Prop where
  | object {v : Payload} {test : Expect} :
      TemporalDefault.Matches v test → Matched (.fresh v) (.date test)
  | number {n : Int} : (Literal.integer n).Exact → Matched (.number n) (.integer n)

theorem matched {test : Expected} (ok : matchesResult o test) : Matched o test := by
  cases o <;> cases test <;> try cases ok
  · exact .object (TemporalDefault.matched ok)
  · rw [matchesResult,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [ok.2]
    exact .number (TemporalConstruct.Literal.exact_value ok.1)

inductive ReturnedValue (r : Realm) (s : Subject) (u : World S) : Outcome → World S → Prop where
  | number {n : Int} : ReturnedValue r s u (.number n) u
  | object {v : Payload} {n : ObjectId} {t : World S} :
    u.create r.prototype v = some (n,t) → u.Created r.prototype v n t →
    t.internal n = some v → Ready r t (family s) n → ReturnedValue r s u (.fresh v) t

theorem result (r : Realm) (u : World S) (ok : Calculation s a o) :
    ∃ t, ReturnedValue r s u o t ∧ u.extendsHeap t := by
  cases o with
  | number => exact ⟨u,.number,World.unchanged _⟩
  | fresh v =>
    obtain ⟨fam,valid⟩ := shape ok
    obtain ⟨n,t,made,state⟩ := World.created u r.prototype valid
    have data := state.2.2.2.1
    have node := state.2.2.1
    rw [fam] at node
    exact ⟨t,.object made state data ⟨v,data,fam,valid,node⟩,state.2.2.2.2.2.2⟩

end JsProof.Test262.TemporalInlineOptions
