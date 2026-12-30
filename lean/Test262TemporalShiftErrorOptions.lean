import Test262TemporalShiftErrorSyntax

/-!
Read overflow through the actual proxy before validating arithmetic. Its conversion order is the same for constrain and reject. Discarding the splice result empties the original observation log in either case.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShiftError
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.ShiftError
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Ready Live)
open TemporalLex (take Reader word string Tokens)
open Objects.Temporal.Observed
open Objects.Temporal.Options (Field ascii)
open GeneratorMeta (key V)
open TemporalObserved (Handles Installed install critical critical_get)
variable {S : Type} {r : Realm} {f : Family} {w u t z : World S} {strict reject sub : Bool}
variable {a i j k h : ObjectId} {x y : Input} {b : Bag} {p : Program} {trial : Trial}
variable {v : Payload} {d : Duration} {es : List Event} {s : Text}

def text (reject : Bool) := if reject then ascii "reject" else ascii "constrain"

def events (reject : Bool) := observe .overflow (.text (text reject))

def Program.labels (p : Program) : List V := p.expected.map fun t => .primitive (.text t)

def policy (p : Program) : Option Bool := do
  let .text value ← fetch .overflow p.bag | none
  let reject := decide (value = text true)
  if value = text reject ∧ supported .overflow (.text value) = true ∧
     Options.read false value .overflow = .next ∧ p.labels.length ≤ Arrays.maxLength ∧
     TemporalObserved.agrees ((events reject).map Event.label) p.expected = true then
    return reject
  else none

structure Policy (p : Program) (reject : Bool) : Prop where
  lookup : fetch .overflow p.bag = some (.text (text reject))
  reads : ∀ log, critical p.bag log .overflow =
    some ((Entry.text (text reject)).value,log ++ events reject)
  allowed : Options.read false (text reject) .overflow = .next
  size : p.labels.length ≤ Arrays.maxLength
  same : (events reject).map Event.label = p.expected
  cleared : TemporalOverflowRead.Reset (events reject)

theorem selected (ok : policy p = some reject) : Policy p reject := by
  unfold policy at ok
  obtain ⟨q,got,ok⟩ := Assign.bind_some_iff.mp ok
  cases q with
  | text value =>
    dsimp only at ok
    split at ok
    · rename_i allowed
      cases ok
      obtain ⟨eq,valid,step,small,log⟩ := allowed
      rw [eq] at got valid step
      refine ⟨got,fun log => critical_get log got valid,step,small,
        TemporalObserved.agrees_iff.mp log,?_⟩
      cases h : decide (value = text true) <;> exact TemporalOverflowRead.short_reset
    · cases ok
  | _ => cases ok

structure Reads (w : World S) (p : Program) (reject : Bool) (h i : ObjectId) : Prop where
  reflected : ∀ call, Objects.get call w.heap h (TemporalOptions.fieldKey .overflow) (.object i) 1 =
    some (.normal (Entry.text (text reject)).value,w.heap)
  converted : critical p.bag [] .overflow =
    some ((Entry.text (text reject)).value,events reject)
  allowed : Options.read false (text reject) .overflow = .next

theorem reads (ok : Policy p reject) (live : Handles p.bag p.labels w a h i) :
    Reads w p reject h i := ⟨live.reflect ok.lookup,ok.reads [],ok.allowed⟩

end JsProof.Test262.TemporalShiftError
