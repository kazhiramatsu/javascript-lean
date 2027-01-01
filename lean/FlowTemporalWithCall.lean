import FlowTemporalWithPropose

/-!
Shared call prefix. Resolve the receiver and its inherited method
before building the field bag. Reject mode reads the overflow option
exactly once in this plan. The slot gate passes the original receiver
and argument list to every continuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWith
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At OptionAt put)
open TopLevel (Env)
open TemporalDense
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j id opt : ObjectId} {v z : DateValue} {r : TemporalMerge.Realm}
  {strict reject : Bool} {p : Params} {e f g : Env}
  {target : Object} {fields : Fields} {args : List V} {exp : TemporalMerge.Expected}

variable {rest : Plan S} {src : TemporalMerge.Source}

def receiver (r : TemporalMerge.Realm) (p : Params) (v : DateValue) (id : ObjectId)
    (rest : Plan S) : Plan S :=
  before (fun w a => At r p v w a id) <|
    probe id (key "with") (.object r.fn) rest

theorem receiver_iff :
    Pass (receiver r p v id rest) w a t b ↔ At r p v w a id ∧
      TemporalWorld.ReadsAt 2 w id (key "with") (.object r.fn) ∧ Pass rest w a t b := by
  rw [receiver,before_iff,probe_iff]

def policy (r : TemporalMerge.Realm) (opt : ObjectId) (rest : Plan S) : Plan S :=
  before (fun w _ => w.heap.node opt = some (TemporalMerge.options r.base) ∧ w.internal opt = none) <|
    seq (expect (TemporalWorld.checkAt 1 opt (key "overflow") (str "reject")) ()) rest

theorem policy_iff :
    Pass (policy r opt rest) w a t b ↔ OptionAt r.base w opt ∧ Pass rest w a t b := by
  rw [policy,before_iff,seq_iff]
  constructor
  · rintro ⟨info,u,l,read,step⟩
    obtain ⟨ran,rfl⟩ := expect_iff.mp read
    obtain ⟨_,rfl⟩ := TemporalWorld.checkAt_iff.mp ran
    exact ⟨info,step⟩
  · rintro ⟨info,step⟩
    exact ⟨info,_,_,expect_iff.mpr ⟨TemporalWorld.checkAt_iff.mpr ⟨info.read,rfl⟩,rfl⟩,step⟩

def Enters (p : Params) (id : ObjectId) (args : List V) (w : World S) :=
  ∀ next : ObjectId → List V → Heap S → Option (Objects.Outcome S Unit),
    enter w.slots (.require p.kind.family) (.object id) args w.heap next = next id args w.heap

def gate (p : Params) (id : ObjectId) (args : List V) (rest : Plan S) : Plan S :=
  seq (expect (TemporalInvalidComposition.gate p.site id args) ()) rest

theorem gate_iff :
    Pass (gate p id args rest) w a t b ↔ Enters p id args w ∧ Pass rest w a t b := by
  rw [gate,seq_iff]
  constructor
  · rintro ⟨u,l,run,tail⟩
    obtain ⟨test,rfl⟩ := expect_iff.mp run
    obtain ⟨valid,rfl⟩ := TemporalInvalidComposition.gate_iff.mp test
    exact ⟨valid Unit,tail⟩
  · rintro ⟨h,tail⟩
    have ok : w.slots id p.kind.family = true := by
      cases tag : w.slots id p.kind.family with
      | true => rfl
      | false =>
        have probe := h (fun _ _ _ => none)
        rw [enter,Gate.allows,carries,tag] at probe
        contradiction
    exact ⟨_,_,expect_iff.mpr ⟨TemporalInvalidComposition.gate_iff.mpr
      ⟨fun _ k => accepted ok args w.heap k,rfl⟩,rfl⟩,tail⟩

end JsProof.Test262.TemporalWith
