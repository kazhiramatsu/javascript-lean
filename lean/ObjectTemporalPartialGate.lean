import ObjectTemporalPayload

/-!
IsPartialTemporalObject and the TypeError branch of with. Reads are
sequenced on the heap left by the preceding operation. The argument's
slot is checked before either property access, even if the object has
own accessors for both names. Abrupt completions propagate unchanged.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Partial
open Values (Number Text)

/-- The slot list is deliberately narrower than the Temporal namespace. -/
def excluded : Family → Bool
  | .instant | .duration => false
  | _ => true

inductive Property where
  | calendar | timeZone
  deriving DecidableEq, Repr, Lean.ToExpr

abbrev Getter (S : Type) := ObjectId → Property → Heap S → Option (Outcome S Value)

variable {S A : Type}

def absent : Value → Bool
  | .primitive .undef => true
  | _ => false

def read (get : Getter S) (i : ObjectId) (k : Property) (h : Heap S)
    (next : Heap S → Option (Outcome S Bool)) : Option (Outcome S Bool) := do
  let seen ← get i k h
  seen.bind fun v t => if absent v then next t else some (.normal false,t)

def inspect (w : World S) (get : Getter S) : Value → Option (Outcome S Bool)
  | .object i =>
    if (w.internal i).any (fun x => excluded x.family) then some (.normal false,w.heap)
    else read get i .calendar w.heap fun t =>
      read get i .timeZone t fun u => some (.normal true,u)
  | _ => some (.normal false,w.heap)

def require (w : World S) (get : Getter S) (x : Value)
    (next : Heap S → Option (Outcome S A)) : Option (Outcome S A) := do
  let seen ← inspect w get x
  seen.bind fun ok h => if ok then next h else some (.typeError,h)

theorem branded {w : World S} {i : ObjectId} {v : Payload}
    (slot : w.internal i = some v) (blocked : excluded v.family = true)
    (get : Getter S) (next : Heap S → Option (Outcome S A)) :
    require w get (.object i) next = some (.typeError,w.heap) := by
  simp only [require,inspect,slot,Option.any_some,blocked,↓reduceIte]
  rfl

theorem primitive (w : World S) (d : Values.Datum) (get : Getter S)
    (next : Heap S → Option (Outcome S A)) :
    require w get (.primitive d) next = some (.typeError,w.heap) := rfl

theorem symbol (w : World S) (s : SymbolId) (get : Getter S)
    (next : Heap S → Option (Outcome S A)) :
    require w get (.symbol s) next = some (.typeError,w.heap) := rfl

theorem undef : absent .undef = true := rfl

theorem noSlot {w : World S} {i} (slot : w.internal i = none) (get : Getter S) :
    inspect w get (.object i) =
      read get i .calendar w.heap (fun t => read get i .timeZone t fun u => some (.normal true,u)) := by
  rw [inspect,slot]; rfl

theorem skip {get : Getter S} {i k h t}
    (hit : get i k h = some (.normal .undef,t))
    (next : Heap S → Option (Outcome S Bool)) : read get i k h next = next t := by
  rw [read,hit]; rfl

theorem decline {get : Getter S} {i k h x t}
    (hit : get i k h = some (.normal x,t)) (defined : absent x = false)
    (next : Heap S → Option (Outcome S Bool)) : read get i k h next = some (.normal false,t) := by
  rw [read,hit]
  change (if absent x then next t else some (.normal false,t)) = _
  rw [defined]; rfl

theorem propagate {get : Getter S} {i k h x t}
    (hit : get i k h = some (.throwValue x,t))
    (next : Heap S → Option (Outcome S Bool)) : read get i k h next = some (.throwValue x,t) := by
  rw [read,hit]; rfl

theorem first {w : World S} {get : Getter S} {i x t}
    (slot : w.internal i = none) (found : get i .calendar w.heap = some (.normal x,t))
    (defined : absent x = false) (next : Heap S → Option (Outcome S A)) :
    require w get (.object i) next = some (.typeError,t) := by
  rw [require,noSlot slot,decline found defined]
  rfl

theorem second {w : World S} {get : Getter S} {i x t u}
    (slot : w.internal i = none) (missing : get i .calendar w.heap = some (.normal .undef,t))
    (found : get i .timeZone t = some (.normal x,u))
    (defined : absent x = false) (next : Heap S → Option (Outcome S A)) :
    require w get (.object i) next = some (.typeError,u) := by
  rw [require,noSlot slot,skip missing,decline found defined]
  rfl

theorem clear {w : World S} {get : Getter S} {i t u}
    (slot : w.internal i = none) (missing : get i .calendar w.heap = some (.normal .undef,t))
    (other : get i .timeZone t = some (.normal .undef,u))
    (next : Heap S → Option (Outcome S A)) :
    require w get (.object i) next = next u := by
  rw [require,noSlot slot,skip missing,skip other]
  rfl

theorem calendar_throws {w : World S} {get : Getter S} {i v t}
    (slot : w.internal i = none) (failure : get i .calendar w.heap = some (.throwValue v,t))
    (next : Heap S → Option (Outcome S A)) :
    require w get (.object i) next = some (.throwValue v,t) := by
  rw [require,noSlot slot,propagate failure]
  rfl

theorem zone_throws {w : World S} {get : Getter S} {i v t u}
    (slot : w.internal i = none) (missing : get i .calendar w.heap = some (.normal .undef,t))
    (failure : get i .timeZone t = some (.throwValue v,u))
    (next : Heap S → Option (Outcome S A)) :
    require w get (.object i) next = some (.throwValue v,u) := by
  rw [require,noSlot slot,skip missing,propagate failure]
  rfl

end JsProof.Objects.Temporal.Partial
