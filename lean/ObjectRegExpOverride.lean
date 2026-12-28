import ObjectRegExpFlagSpelling
import ObjectRegExpSyntaxError
import ObjectRegExpDispatchLaws

/-! ECMA-262 (2025) §§22.2.3.3 and 22.2.4.1. Continue the generic
dispatch with allocation, two possibly effectful conversions and
the invalid-flags branch. Normal flag validation is outside this
partial operation. A conversion can instead raise an earlier error. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpOverride
open Values (Text)
open RegExpConstructor (Ops raw convert protoKey)
open RegExpDispatch (Choice Mode Slots)
open RegExpSpelling (invalid)
open Outcome (after)
variable {S : Type}

def pending (ops : Ops S) (h : Heap S) := h.allocate (raw ops.proto)

def enter (ops : Ops S) (err : ObjectId) (p f : Value) (base : Value) (h : Heap S) :=
  if base = .object ops.proto then
    after (convert ops (pending ops h).2 p) fun source t =>
      after (convert ops t f) (RegExpSyntaxError.validate invalid err source)
  else none

def resume (ops : Ops S) (err : ObjectId) (choice : Choice) (h : Heap S) :
    Option (Outcome S Value) :=
  match choice with
  | .reuse i => some (.normal (.object i),h)
  | .prepare p f =>
    after (get ops.getter h ops.ctor protoKey (.object ops.ctor) ops.fuel)
      (enter ops err p f)

def run (ops : Ops S) (slots : Slots) (err : ObjectId) (m : Mode) (h : Heap S)
    (i : ObjectId) (f : Value) :=
  after (RegExpDispatch.run ops slots m h i f) (resume ops err)

def Malformed (f : Text) :=
  ∃ cs : List Char, cs.map Char.toNat = f ∧
    ∀ strict, ¬ Test262.Negative.RegExp.Permitted strict (.flags cs)

theorem malformed (bad : invalid s f = true) : Malformed f := by
  unfold invalid at bad
  split at bad
  next cs eq =>
    have no := (Bool.not_eq_true' _).mp bad
    refine ⟨cs,(RegExpFault.exact_input eq).1,?_⟩
    intro strict yes
    exact Bool.noConfusion (no.symm.trans ((RegExpSpelling.permits cs strict).mpr yes))
  next => cases bad

theorem earlier {ops : Ops S}
    (base : Get ops.getter h ops.ctor protoKey (.object ops.ctor) ops.fuel
      (.normal (.object ops.proto),h))
    (bad : convert ops (pending ops h).2 p = some (.throwValue e,t))
    (err : ObjectId) (f : Value) :
    resume ops err (.prepare p f) h = some (.throwValue e,t) := by
  rw [resume,get_iff.mp base]
  change enter ops err p f (.object ops.proto) h = _
  rw [enter,ite_eq_left rfl,bad]
  rfl

end JsProof.Objects.RegExpOverride
