import FlowTemporalFutureRoute

/-!
Receiver entry is shared by all Temporal instance calls. Acceptance
for a single pure continuation implies acceptance for *every* continuation,
with the same actual receiver, argument vector and heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFutureComposition
open Objects Objects.Temporal TemporalFuture
open TemporalInvalid (Realm Ready text)
open GeneratorMeta (V key ascii)
open Values (Text Number)
open TemporalConstruct (Input Literal)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff bind_iff
  checkAt checkAt_iff path path_iff binding binding_iff)
open TemporalInvalidComposition (test_step)
open Flow (Runs)
variable {S : Type} {w t u z h : World S} {r : Realm} {p : TemporalFuture.Program}
  {strict : Bool} {sys : Machine S} {i j k n m : Nat} {global : Object}
  {x : Text} {args : List V} {f : Family} {v : Payload} {env : CalendarId.Host}


def gate (f : Family) (i : ObjectId) (args : List V) : Code S Unit :=
  .read fun w =>
    match enter w.slots (.require f) (.object i) args w.heap
        (fun _ _ h => some (.normal (),h)) with
    | some (.normal (),_) => .done ()
    | _ => .blocked "missing Temporal receiver slot"

def Enters (w : World S) (f : Family) (i : ObjectId) (args : List V) :=
  ∀ (A : Type) (k : ObjectId → List V → Heap S → Option (Outcome S A)),
    enter w.slots (.require f) (.object i) args w.heap k = k i args w.heap

theorem gate_iff : Runs sys (gate f i args) w () t ↔ Enters w f i args ∧ w = t := by
  rw [gate,Runs.read_iff]
  constructor
  · intro ran
    cases hit : w.slots i f with
    | false => rw [enter,Gate.allows,carries,hit] at ran; cases ran
    | true =>
      rw [accepted hit] at ran
      cases ran
      exact ⟨fun _ k => accepted hit args w.heap k,rfl⟩
  · rintro ⟨ok,rfl⟩
    rw [ok]
    exact .done

def member (p : TemporalFuture.Program) (i : ObjectId) (args : List V) : Code S Unit :=
  if p.op.member then gate p.family i args else .done ()

theorem member_iff : Runs sys (member p i args) w () t ↔
    (p.op.member = true → Enters w p.family i args) ∧ w = t := by
  unfold member
  cases p.op.member with
  | true =>
    rw [ite_eq_left rfl,gate_iff]
    exact ⟨fun ⟨ok,eq⟩ => ⟨fun _ => ok,eq⟩,fun ⟨ok,eq⟩ => ⟨ok rfl,eq⟩⟩
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    exact ⟨fun run => by cases run;exact ⟨fun bad => False.elim (Bool.false_ne_true bad),rfl⟩,
      fun ⟨_,eq⟩ => by cases eq;exact .done⟩

end JsProof.Test262.TemporalFutureComposition
