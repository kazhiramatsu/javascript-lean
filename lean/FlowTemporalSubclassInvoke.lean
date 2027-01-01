import FlowTemporalSubclassCreate

/-!
Read internal slots (or ignore a static receiver), compute the method's
payload, allocate and verify the actual prototype. The equivalence holds
before making any assumption on the receiver or helper fixture.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSubclassComposition
open Objects Objects.Temporal TemporalSubclass
open Values (Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u z : World S} {r : TemporalSubclass.Realm} {p : TemporalSubclass.Program}
  {strict : Bool} {sys : Machine S} {q : Request} {c : Trial} {cs ds : List Trial} {x : Payload}
  {y : ResultValue} {b : Option Payload} {i j k : ObjectId} {ids : List ObjectId}
  {self : V} {e : Expect}

def slots (q : Request) (self : V) : Code S (Option Payload) :=
  .read fun z => pick (readSlots q z self)

theorem slots_iff :
    Flow.Runs sys (slots q self) z b t ↔ readSlots q z self = some b ∧ z = t := by
  rw [slots,Flow.Runs.read_iff,pick_iff]

def call (r : TemporalSubclass.Realm) (q : Request) (self : V) :
    Code S (ResultValue × ObjectId) :=
  (slots q self).bind fun base =>
    (pick (q.invoke base)).bind fun y =>
      (construct r y).bind fun i => .done (y,i)

theorem steps :
    invoke r q z self = some (y,i,t) ↔
      ∃ b, readSlots q z self = some b ∧ q.invoke b = some y ∧ create r y z = some (i,t) := by
  constructor
  · intro got
    rw [invoke] at got
    cases base : readSlots q z self with
    | none => rw [base] at got; cases got
    | some b =>
      rw [base] at got
      change (q.invoke b).bind _ = _ at got
      cases op : q.invoke b with
      | none => rw [op] at got; cases got
      | some answer =>
        rw [op] at got
        change (create r answer z).bind _ = _ at got
        cases hit : create r answer z with
        | none => rw [hit] at got; cases got
        | some pair =>
          obtain ⟨j,u⟩ := pair
          rw [hit] at got
          cases got
          exact ⟨b,rfl,op,hit⟩
  · rintro ⟨b,base,op,hit⟩
    rw [invoke,base]
    change (q.invoke b).bind _ = _
    rw [op]
    change (create r y z).bind _ = _
    rw [hit]
    rfl

theorem call_iff :
    Flow.Runs sys (call r q self) z (y,i) t ↔ invoke r q z self = some (y,i,t) := by
  rw [call,Flow.Runs.bind_iff,steps]
  constructor
  · rintro ⟨b,_,read,rest⟩
    obtain ⟨hit,rfl⟩ := slots_iff.mp read
    obtain ⟨_,_,opRead,tail⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨op,rfl⟩ := pick_iff.mp opRead
    obtain ⟨_,_,made,done⟩ := Flow.Runs.bind_iff.mp tail
    cases done
    exact ⟨b,hit,op,(construct_iff.mp made).creates⟩
  · rintro ⟨b,hit,op,made⟩
    exact ⟨b,z,slots_iff.mpr ⟨hit,rfl⟩,Flow.Runs.bind_iff.mpr ⟨y,z,pick_iff.mpr ⟨op,rfl⟩,
      Flow.Runs.bind_iff.mpr ⟨i,t,construct_iff.mpr (allocation made),.done⟩⟩⟩

theorem static_receiver (noInstance : q.init = none) (other : V) :
    Flow.Runs sys (call r q self) z (y,i) t ↔ Flow.Runs sys (call r q other) z (y,i) t := by
  rw [call_iff,call_iff,independent q noInstance r z self other]

end JsProof.Test262.TemporalSubclassComposition
