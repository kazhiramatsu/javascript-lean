import Test262IteratorResizeEditRealm
import FlowLinearOptional
import FlowLinearGuard
import FlowLinearIsolate

/-! Operations shared by generic array methods borrowed for resizable
views. Use the current buffer on every read. A missing index yields
undefined, whereas an unsupported key blocks. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeAccess
open Flow.Linear (Code machine effect fetch require insist isolate sequence)
open Flow (Runs)
open Objects (ObjectId Key)
open Objects.Assign (indexKey lengthKey)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Values (Datum)
open TypedArrayResize (format)
open GeneratorMeta (V num)
open IteratorResize (Buffer Region Image owner extent span)
open IteratorResizeCallback (emitted cells atIndex concrete normalize)
open IteratorResizeEdit (Memory memory fromValue base)
open ForOf.Resize (scalar conversion load)
variable {e : Element} {le big : Bool} {s t : Buffer} {r : Region} {b d : Block}
  {i n x : Nat} {v : V}

def get (r : Region) (big : Bool) (id : ObjectId) (k : Key) : Code Memory V :=
  require (id = owner) <| .read fun h =>
    if k = lengthKey then .done (num (cells r h.extra))
    else fetch k.arrayIndex fun i => .done ((atIndex big r h.extra i).getD .undef)

def has (r : Region) (big : Bool) (id : ObjectId) (k : Key) : Code Memory Bool :=
  require (id = owner) <| fetch k.arrayIndex fun i => .read fun h =>
    .done ((atIndex big r h.extra i).isSome)

def put (r : Region) (big : Bool) (id : ObjectId) (k : Key) (v : V) : Code Memory (Objects.Completion Unit) :=
  require (id = owner) <| fetch (fromValue v) fun n =>
  insist (decide (n < 21 ∧ v = emitted big n)) <| fetch k.arrayIndex fun i =>
    .read fun h => insist (decide (i < cells r h.extra)) <|
      .write {h with extra := IteratorStable.setCell h.extra (r.offset+i) n} (.done (.normal ()))

theorem get_eq (r : Region) (big : Bool) (id : ObjectId) (k : Key) (h : Memory) :
    effect (get r big id k) h = (IteratorResizeEdit.fetch r big h id k).map (fun v => (v,h)) := by
  rw [get,Flow.Linear.require_eq,effect,IteratorResizeEdit.fetch]
  by_cases same : id = owner
  · subst id
    by_cases length : k = lengthKey
    · rw [ite_eq_left length,ite_eq_left length]; rfl
    · rw [ite_eq_right length,ite_eq_right length]
      cases k.arrayIndex <;> rfl
  · rw [show (guard (id = owner) : Option Unit) = none by rw [guard,ite_eq_right same]; rfl]
    rfl

theorem has_eq (r : Region) (big : Bool) (id : ObjectId) (k : Key) (h : Memory) :
    effect (has r big id k) h = (IteratorResizeEdit.existsAt r big h id k).map (fun v => (v,h)) := by
  rw [has,Flow.Linear.require_eq,IteratorResizeEdit.existsAt]
  by_cases same : id = owner
  · subst id; cases k.arrayIndex <;> rfl
  · rw [show (guard (id = owner) : Option Unit) = none by rw [guard,ite_eq_right same]; rfl]
    rfl

theorem put_eq (r : Region) (big : Bool) (id : ObjectId) (k : Key) (v : V) (h : Memory) :
    effect (put r big id k v) h =
      IteratorResizeEdit.put r big h id k v := by
  rw [put,Flow.Linear.require_eq,IteratorResizeEdit.put]
  apply Flow.Linear.continue_eq
  intro
  apply Flow.Linear.lookup_eq
  intro n
  rw [Flow.Linear.test]
  apply Flow.Linear.continue_eq
  intro
  apply Flow.Linear.lookup_eq
  intro i
  rw [effect,Flow.Linear.test]
  rfl

end JsProof.Test262.ResizeAccess
