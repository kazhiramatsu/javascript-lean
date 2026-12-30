import Test262TemporalZonedEventsRealm

/-!
Thread allocations through both conversions for a static compare.
Member calls require the ZonedDateTime internal slot. The trace
records the actual result, including the null value of a transition
search in UTC, even though the Script discards the return value.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZonedEvents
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
open TemporalFieldEvents (Fresh)
open TemporalDisplayEvents (reads)
open Rounding (interval signed Difference)
open Precision (Settings Fields)
open Options (Measure)
open TemporalFieldEvents (Resolved present)
open TemporalBuiltin (PrototypeSlot ValueSlot)

variable {S : Type} {r : Realm} {w t : World S} {s : Action} {i : Input} {x : Int}

def Received (strict : Bool) (r : Realm) (s : Action) (w : World S)
    (name : String) (i : Input) (x : Int) (u : World S) :=
  ∃ id, New r w i id u ∧ Bound strict name (.object id) ∧ Member r s u id ∧
    u.internal id = some (.zonedUTC x) ∧
    ∀ (args : List V) (A : Type) (k : ObjectId → List V → Heap S → Option (Outcome S A)),
      enter u.slots (.require .zonedDateTime) (.object id) args u.heap k = k id args u.heap

theorem receive (strict : Bool) (name : String) (c : Context r s w)
    (proto : s.proto = true) (h : start i x) :
    ∃ u, Received strict r s w name i x u ∧ w.extendsHeap u := by
  obtain ⟨id,u,make,state⟩ := w.created r.prototype (v := .zonedUTC x) h.2.2.2.2
  have grow := state.2.2.2.2.2.2
  have slot := state.2.2.2.1
  have recv : Ready r u .zonedDateTime id :=
    ⟨_,slot,rfl,state.1,state.2.2.1⟩
  exact ⟨u,⟨id,⟨_,h.1,h.2,make,state⟩,bound _ _ _,lookup (c.preserved grow) proto recv,slot,
    fun args _ k => Objects.Temporal.accepted recv.branded args u.heap k⟩,grow⟩

def Allocated (r : Realm) (w : World S) (n : Int) (t : World S) :=
  ∃ j, Fresh r (.zonedUTC n) w j t

theorem allocate (r : Realm) (w : World S) (ok : validInstant x = true) :
    ∃ t, Allocated r w x t ∧ w.extendsHeap t := by
  obtain ⟨j,t,make,state⟩ := w.created r.prototype (v := .zonedUTC x) ok
  exact ⟨t,⟨j,make,state⟩,state.2.2.2.2.2.2⟩

inductive Run (strict : Bool) (r : Realm) (w : World S) (log : Events) :
    Action → V → World S → Prop where
  | compare {a b x y u t} : Both a b log →
      Resolved .zonedDateTime false a (.zonedUTC x) → Allocated r w x u →
      Resolved .zonedDateTime false b (.zonedUTC y) → Allocated r u y t →
      Run strict r w log (.compare a b) (.primitive (.number (.ofInt (order x y)))) t
  | equals {input b x y u t} :
      Received strict r (.equals input b) w "instance" input x u →
      Seen b fields log → Resolved .zonedDateTime false b (.zonedUTC y) → Allocated r u y t →
      Run strict r w log (.equals input b) (.primitive (.flag (decide (x = y)))) t
  | transition {input b x forward t} :
      Received strict r (.transition input b) w "zdt" input x t → Seen b transitionSteps log →
      direction b = some forward → (∀ k, ¬TemporalZonedEvents.transition utcOffset x k forward) →
      Run strict r w log (.transition input b) (.primitive .null) t
  | round {input b spare x y u j t} :
      Received strict r (.round input b spare) w "instance" input x u →
      Seen b roundSteps log → Rounded x b y → Fresh r (.zonedUTC y) u j t →
      Run strict r w log (.round input b spare) (.object j) t

end JsProof.Test262.TemporalZonedEvents
