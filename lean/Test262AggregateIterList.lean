import Test262ErrorSequencePhases
import ObjectArrayCreate
import ObjectIteratorDirect

/-!
ECMA-262 §20.5.7.1.1, §§7.4.10 and 7.4.16. Reuse IteratorSpread and ObjectIteratorDirect over the actual heap. The fresh errors array is created only after exhaustion. An abrupt step propagates its exact heap and thrown value without IteratorClose. An unsupported read or exhausted budget is not a JS exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AggregateIter
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorCause (hidden)
open Assignment.Closing (Hooks)
open Keyed.Constructor (Reason nextKey doneKey valueKey)

abbrev V := Objects.Value
variable {S : Type}

abbrev Receipt (S : Type) := Spread.Receipt (Heap S) (Option Reason) V
def errorsKey := varKey "errors"

def publish (proto i : ObjectId) (h : Heap S) (items : List V) : Option (Outcome S V) := do
  let arr ← Arrays.literal (some proto) (items.map some)
  let (j,t) := h.allocate arr
  Outcome.after (ErrorCause.define i errorsKey (.object j) t) fun _ z =>
    some (.normal (.object i),z)

def Published (proto i : ObjectId) (h : Heap S) (items : List V) (out : Outcome S V) :=
  ∃ arr t, Arrays.literal (some proto) (items.map some) = some arr ∧
    ErrorCause.Defined i errorsKey (.object h.nodes.length) (h.allocate arr).2 (.normal (),t) ∧
    out = (.normal (.object i),t)

theorem publish_iff {h : Heap S} :
    publish proto i h items = some out ↔ Published proto i h items out := by
  unfold publish
  constructor
  · intro ok
    obtain ⟨arr,built,hit⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨answer,t⟩,defined,answer'⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨o,seen,ext,fresh,eq⟩ := ErrorCause.define_iff.mp defined
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    cases answer'
    exact ⟨arr,_,built,⟨o,seen,ext,fresh,rfl⟩,rfl⟩
  · rintro ⟨arr,t,built,defined,rfl⟩
    exact Assign.bind_some_iff.mpr ⟨arr,built,Assign.bind_some_iff.mpr
      ⟨_,ErrorCause.define_iff.mpr defined,rfl⟩⟩

def finish (proto i : ObjectId) (r : Receipt S) : Option (Outcome S V) :=
  match r.exit with
  | .abrupt _ none => none
  | .abrupt _ (some e) => some (e.completion,r.state)
  | .exhausted => publish proto i r.state r.items

def Finished (proto i : ObjectId) (r : Receipt S) (out : Outcome S V) :=
  match r.exit with
  | .abrupt _ none => False
  | .abrupt _ (some e) => out = (e.completion,r.state)
  | .exhausted => Published proto i r.state r.items out

theorem finish_iff {r : Receipt S} : finish proto i r = some out ↔ Finished proto i r out := by
  unfold finish Finished
  cases r.exit with
  | exhausted => exact publish_iff
  | abrupt _ e =>
    cases e with
    | none => exact ⟨(fun eq => by cases eq),fun bad => bad.elim⟩
    | some e => exact ⟨fun eq => (Option.some.inj eq).symm,fun eq => congrArg some eq.symm⟩

def consume (ops : Hooks S) (self key proto fuel : Nat) : ErrorSequence.Finish S :=
  fun i h => (Spread.expand (Iteration.operations ops true self key) h fuel).bind (finish proto i)

def Consumed (ops : Hooks S) (self key proto : Nat) (i : ObjectId) (h : Heap S) (out : Outcome S V) :=
  ∃ r, Spread.Expands (Iteration.operations ops true self key) h r ∧ Finished proto i r out

theorem consume_iff {h : Heap S} :
    (∃ fuel, consume ops self key proto fuel i h = some out) ↔ Consumed ops self key proto i h out := by
  constructor
  · rintro ⟨_,got⟩
    obtain ⟨r,run,done⟩ := Assign.bind_some_iff.mp got
    exact ⟨r,Spread.expand_sound run,finish_iff.mp done⟩
  · rintro ⟨r,run,done⟩
    exact ⟨r.items.length+1,Assign.bind_some_iff.mpr
      ⟨r,run.run (Nat.lt_succ_self _),finish_iff.mpr done⟩⟩

theorem Consumed.deterministic {h : Heap S} (a : Consumed ops self key proto i h out)
    (b : Consumed ops self key proto i h other) : out = other := by
  obtain ⟨u,one,ok⟩ := a
  obtain ⟨v,two,yes⟩ := b
  cases one.deterministic two
  exact Option.some.inj ((finish_iff.mpr ok).symm.trans (finish_iff.mpr yes))

theorem no_publication {h : Heap S} {r : Receipt S}
    (run : Spread.Expands (Iteration.operations ops true self key) h r)
    (failed : r.exit = .abrupt phase (some e)) (proto i : ObjectId) :
    Consumed ops self key proto i h (e.completion,r.state) := by
  refine ⟨r,run,?_⟩
  unfold Finished
  rw [failed]

end JsProof.Test262.AggregateIter
