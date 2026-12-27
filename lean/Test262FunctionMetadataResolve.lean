import Test262FunctionMetadataCreate

/-!
Resolve identities without invoking accessors. Property traversal is
restricted to present ordinary data properties. The explicit descriptor
form selects a getter or setter function without running its body.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.FunctionMetadata
open Values Objects

def ownValue (s : State) (id : ObjectId) (k : Key) : Option JSVal := do
  let o ← s.h.node id
  let .data value .. ← o.own k | none
  return value

def follow (s : State) (v : JSVal) : List Label → Option JSVal
  | [] => some v
  | label::tail => do
    let .object id := v | none
    let k ← label.resolve s
    follow s (← ownValue s id k.key) tail

def Base.eval (s : State) (hint : Text) : Base → Option (JSVal × State)
  | .reference name => do return (← s.read name,s)
  | .fresh item => item.eval s hint

def Path.eval (s : State) (hint : Text) (p : Path) : Option (JSVal × State) := do
  let (v,next) ← p.base.eval s (if p.keys.isEmpty then hint else [])
  return (← follow next v p.keys,next)

def Expression.eval (s : State) (hint : Text) : Expression → Option (JSVal × State)
  | .path p => p.eval s hint
  | .accessor p k role => do
    let (.object receiver,next) ← p.eval s [] | none
    let resolved ← k.resolve next
    let o ← next.h.node receiver
    let .accessor getSlot setSlot .. ← o.own resolved.key | none
    let fn ← match role with
      | .getter => getSlot
      | .setter => setSlot
      | .data => none
    return (.object fn,next)

def installBinding (s : State) (k : Binding) (x : String) :
    Option Expression → Option State
  | none => s.bind k x .undef
  | some e => do
    let (v,next) ← e.eval s (ascii x)
    next.bind k x v

def Destination.hint : Destination → Text
  | .plain x => ascii x
  | .grouped _ | .property .. => []

def newSlot (s : State) (id : ObjectId) (k : Key) (v : JSVal) : Option State := do
  let o ← s.h.node id
  if o.own k = none ∧ o.prototype = none ∧ o.extensible = true then
    return {s with h := s.h.setNode id (o.put k (.fresh v))}
  none

def Destination.write (s : State) (v : JSVal) : Destination → Option State
  | .plain x | .grouped x => s.assign x v
  | .property name slot => do
    let some (.object id) := s.read name | none
    guard (s.plain.contains id && slot != "__proto__")
    newSlot s id (key slot) v

-- No expression can reassign an existing lexical binding while its
-- destination is being resolved. A previously declared target must exist.
def assign (s : State) (dest : Destination) (e : Expression) : Option State := do
  let (v,next) ← e.eval s dest.hint
  dest.write next v

theorem own_read {s id k v} (ok : ownValue s id k = some v)
    (call : Calls Classes.Memory) :
    Get call s.h id k (.object id) 1 (.normal v,s.h) := by
  rw [ownValue] at ok
  obtain ⟨o,node,ok⟩ := splitBind ok
  obtain ⟨d,found,ok⟩ := splitBind ok
  cases d with
  | accessor => cases ok
  | data => cases ok; exact ⟨_,.own node found,.data⟩

theorem property_written {s id k v after} (ok : newSlot s id k v = some after)
    (call : Calls Classes.Memory) :
    Objects.Set call s.h id k v (.object id) 1 (.normal true,after.h) := by
  rw [newSlot] at ok
  obtain ⟨o,node,ok⟩ := splitBind ok
  split at ok
  · rename_i condition
    cases ok
    exact ⟨_,.missing node condition.1 condition.2.1,.absent
      (.create node condition.1 condition.2.2)⟩
  · cases ok
end JsProof.Test262.FunctionMetadata
