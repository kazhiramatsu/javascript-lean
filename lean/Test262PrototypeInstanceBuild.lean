import ObjectPlainReceiver
import Test262EnumerateOwnFlagRead

/-!
Only the selected intrinsic method identities have observable type.
Either construct a fresh object, with an optional actual assignment
to the constructor's prototype, or allocate a one-field data literal.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeInstance
open Objects Values
open EnumerateOwnFlag (Query standard fresh hooks dispatch CallsQuery dispatched)
open Assignments (ascii)

inductive Source where
  | simple (field : Text) (num : Nat)
  | replace (field parent body actual : Text)
  | literal (field : Text) (b : Bool)
  deriving Repr, Lean.ToExpr

def ctor := fresh.put PlainReceiver.prototype (.data (.object 2) true false false)

def base := fresh.put (.string (ascii "constructor")) (.data (.object 1) true false true)

def blank (proto : Object) : Heap Unit := ⟨[standard,ctor,base,proto,{},{}],()⟩

def seed := blank fresh

def custom (parent body : Text) :=
  blank (fresh.put (.string parent) (.fresh (.primitive (.text body))))

def allocate : Source → Option (ObjectId × Heap Unit)
  | .simple field num =>
    PlainReceiver.build hooks.call seed 1 (.string field) (.primitive (.number (.ofNat num))) 4
  | .replace field parent body actual => do
    let t ← PlainReceiver.wrote hooks.call (custom parent body) 1 PlainReceiver.prototype (.object 3) 4
    PlainReceiver.build hooks.call t 1 (.string field) (.primitive (.text actual)) 4
  | .literal field b =>
    some (seed.allocate (fresh.put (.string field) (.fresh (.primitive (.flag b)))))

def Created (i : ObjectId) (h : Heap Unit) : Source → Prop
  | .simple field num =>
    PlainReceiver.Built hooks.call seed 1 (.string field) (.primitive (.number (.ofNat num))) 4 i h
  | .replace field parent body actual => ∃ t,
    Set hooks.call (custom parent body) 1 PlainReceiver.prototype (.object 3) (.object 1) 4
      (.normal true,t) ∧
    PlainReceiver.Built hooks.call t 1 (.string field) (.primitive (.text actual)) 4 i h
  | .literal field b =>
    seed.allocate (fresh.put (.string field) (.fresh (.primitive (.flag b)))) = (i,h)

theorem created {s i h} (ok : allocate s = some (i,h)) : Created i h s := by
  cases s with
  | simple => exact PlainReceiver.build_iff.mp ok
  | literal => exact Option.some.inj ok
  | replace =>
    obtain ⟨t,write,build⟩ := ForIn.unpack ok
    exact ⟨t,PlainReceiver.wrote_iff.mp write,PlainReceiver.build_iff.mp build⟩

def functionType (id : ObjectId) : Text :=
  if id == Query.owns.id || id == Query.lists.id then ascii "function" else ascii "object"

theorem intrinsic_type (q : Query) : functionType q.id = ascii "function" := by
  cases q <;> rfl

end JsProof.Test262.PrototypeInstance
