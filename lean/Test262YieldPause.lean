import Test262WriteCorrect

set_option backward.match.sparseCases false
namespace JsProof.Test262.Destructuring.Yielding
open Write

/-!
A single yield within a destructuring assignment. When an element's
target contains yield, reference evaluation suspends before the iterator
moves. A default suspends later, after the step, and only for undefined.
A pending rest target has not yet created or filled its result array.
-/

inductive Slot where
  | item (it : Cursor)
  | rest (it : Cursor)
  | field (obj : Value) (key : Key)

def Slot.pending : Slot → List Cursor
  | .item it | .rest it => [it]
  | .field .. => []

def Slot.read : Slot → Action (Value × List Cursor)
  | .item it => do
    let (v,next) ← readItem true it
    return (v,[next])
  | .rest it => do
    let items ← restValues it
    return (← allocate (.array items),[])
  | .field x k => do return (← sourceRead x k,[])

inductive Saved where
  | property (base : Value) (fromSlot : Slot)
  | defaultValue (target : Destination)

structure Pause where
  saved : Saved
  -- Inner to outer. A suspended property target may still have its
  -- own iterator, separate from this list of enclosing iterators.
  enclosing : List Cursor

def interrupt (op : Saved) (outer : List Cursor) : Action Pause := do
  log .suspended
  return ⟨op,outer⟩

abbrev Find := Pattern → Value → List Cursor → Action Pause

def descend (go : Find) (strict : Bool) (source : Slot) (outer : List Cursor) :
    Pattern → Action Pause
  | .member base (.computed (.atom (.read "yield"))) => do
    let v ← expression "" base
    interrupt (.property v source) outer
  | .fallback inner (.atom (.read "yield")) => do
    let dest ← save strict inner
    let (.undef,more) ← source.read | unsupported
    interrupt (.defaultValue dest) (more ++ outer)
  | p => do
    let (v,more) ← source.read
    go p v (more ++ outer)

def elements (go : Find) (strict : Bool) (outer : List Cursor) :
    List Pattern → Cursor → Action Pause
  | [], _ => unsupported
  | [.rest p], it => descend go strict (.rest it) outer p
  | [p], it => descend go strict (.item it) outer p
  | .hole :: tail, it => do
    let (_,next) ← readItem false it
    elements go strict outer tail next
  | .bind x :: tail, it => do
    let dest ← resolve strict x
    let (v,next) ← readItem true it
    put v dest
    elements go strict outer tail next
  | _, _ => unsupported

def locate (strict : Bool) : Nat → Find
  | 0, _, _, _ => unsupported
  | n+1, .array parts, input, outer => do
    elements (locate strict n) strict outer parts (← acquire input)
  | n+1, .object [.property prop p], input, outer => do
    match input with
    | .null | .undef => failWith .typeError
    | _ => descend (locate strict n) strict (.field input (← keyOf prop)) outer p
  | _, _, _, _ => unsupported

theorem key_before_step (go : Find) (strict : Bool) (slot : Slot) (outer : List Cursor)
    (base : Expr) {s t v} (ready : (expression "" base).run s = some (.ok v,t)) :
    (descend go strict slot outer (.member base (.computed (.atom (.read "yield"))))).run s =
      some (.ok ⟨.property v slot,outer⟩,t.push .suspended) := by
  rw [descend,normal_bind ready]
  rfl

theorem missing_after_step (go : Find) (strict : Bool) (slot : Slot) (outer : List Cursor)
    (p : Pattern) {s t u dest more} (ready : (save strict p).run s = some (.ok dest,t))
    (read : slot.read.run t = some (.ok (.undef,more),u)) :
    (descend go strict slot outer (.fallback p (.atom (.read "yield")))).run s =
      some (.ok ⟨.defaultValue dest,more ++ outer⟩,u.push .suspended) := by
  rw [descend,normal_bind ready,normal_bind read]
  rfl

theorem no_default_if_present (go : Find) (strict : Bool) (slot : Slot) (outer : List Cursor)
    (p : Pattern) {s t u dest more v} (ready : (save strict p).run s = some (.ok dest,t))
    (read : slot.read.run t = some (.ok (v,more),u)) (present : v ≠ .undef) :
    (descend go strict slot outer (.fallback p (.atom (.read "yield")))).run s = none := by
  rw [descend,normal_bind ready,normal_bind read]
  cases v <;> first | rfl | exact False.elim (present rfl)

end JsProof.Test262.Destructuring.Yielding
