import Test262TypedArrayRealm
import Test262AssignSyntax

/-! The initial call steps of §§23.2.1–4. Return a completion only
when an abrupt step or an implemented normal return was reached.
Valid receivers do not imply TypeError just because the rest of a
method body is outside the fragment. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayBrands
open Objects TypedArrays Values

abbrev V := Objects.Value

inductive Cause where
  | slot | bounds | comparator | constructor | abstractBody | reference | callable
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Observation where
  | fail (why : Cause)
  | returned (value : V)
  deriving Repr, DecidableEq, Lean.ToExpr

def Observation.completion : Observation → Objects.Completion V
  | .fail _ => .typeError
  | .returned value => .normal value

def number (n : Nat) := Objects.Value.primitive (.number (Number.ofNat n))
def string (s : String) := Objects.Value.primitive (.text (Assignments.ascii s))

def checkReceiver (h : Store) (receiver : V) : Option Observation :=
  match validate h.slots h.load receiver with
  | .typeError =>
    if (read h.slots receiver).isNone then some (.fail .slot) else some (.fail .bounds)
  | _ => none

def checkSlot (h : Store) (receiver : V) : Option Observation :=
  match read h.slots receiver with
  | none => some (.fail .slot)
  | some _ => none

def comparatorOK (h : Store) (args : List V) : Bool :=
  match args with
  | [] | .primitive .undef :: _ => true
  | arg :: _ => h.callable arg

def tag (h : Store) (receiver : V) : Observation :=
  match read h.slots receiver with
  | none => .returned .undef
  | some (_,v) => .returned (string v.element.name)

def inspect (h : Store) (receiver : V) (f : Witness → V) : Observation :=
  match read h.slots receiver with
  | none => .fail .slot
  | some (i,v) => .returned (f (witness h.load i v))

def emptySource (h : Store) : List V → Bool
  | [.object id] =>
    match h.node id with
    | some (.allocated .array) => true
    | _ => false
  | _ => false

-- For from([]), the unmodified array iterator supplies the empty list
-- before TypedArrayCreateFromConstructor invokes %TypedArray% itself.
def factory (h : Store) (receiver : V) (ready : Bool) : Option Observation :=
  if !h.constructible receiver then some (.fail .constructor)
  else if ready && decide (receiver = Objects.Value.object abstractId) then some (.fail .abstractBody)
  else none

def enter (h : Store) (receiver : V) (args : List V) : Route → Option Observation
  | .from => factory h receiver (emptySource h args)
  | .of => factory h receiver true
  | .identity => some (.returned receiver)
  | .validate => checkReceiver h receiver
  | .slot => checkSlot h receiver
  | .comparator =>
    if comparatorOK h args then checkReceiver h receiver else some (.fail .comparator)
  | .buffer => some (inspect h receiver (fun w => .object w.view.buffer))
  | .length => some (inspect h receiver (fun w => number (w.length.getD 0)))
  | .byteLength => some (inspect h receiver (fun w => number w.byteLength))
  | .byteOffset => some (inspect h receiver (fun w => number w.byteOffset))
  | .tag => some (tag h receiver)
  | .generic => none

variable {h : Store} {receiver : V} {i : ObjectId} {v : View}
  {args : List V} {w : Witness}

theorem rejected_slot :
    checkReceiver h receiver = some (.fail .slot) ↔ read h.slots receiver = none := by
  constructor
  · intro bad
    rw [checkReceiver] at bad
    cases val : validate h.slots h.load receiver <;> rw [val] at bad
    · cases bad
    · cases seen : read h.slots receiver with
      | none => rfl
      | some pair => dsimp only at bad;rw [seen] at bad;cases bad
    · cases bad
  · intro bad
    rw [checkReceiver,missing_slot bad]
    dsimp only
    rw [bad];rfl

theorem rejected_bounds :
    checkReceiver h receiver = some (.fail .bounds) ↔
      ∃ i v, read h.slots receiver = some (i,v) ∧
        (witness h.load i v).outOfBounds = true := by
  constructor
  · intro bad
    cases val : validate h.slots h.load receiver with
    | typeError =>
      cases rejected_iff.mp val with
      | inl no => rw [rejected_slot.mpr no] at bad;cases bad
      | inr yes => exact yes
    | _ => rw [checkReceiver,val] at bad;cases bad
  · rintro ⟨i,v,seen,outside⟩
    have bad := rejected_iff.mpr (Or.inr ⟨i,v,seen,outside⟩)
    rw [checkReceiver,bad]
    dsimp only
    rw [seen];rfl

theorem valid_receiver (valid : validate h.slots h.load receiver = .normal w) :
    enter h receiver args .validate = none := by rw [enter,checkReceiver,valid]

theorem slot_first (missing : read h.slots receiver = none) :
    enter h receiver args .slot = some (.fail .slot) ∧
    enter h receiver args .validate = some (.fail .slot) ∧
    enter h receiver args .buffer = some (.fail .slot) ∧
    enter h receiver args .byteOffset = some (.fail .slot) ∧
    enter h receiver args .byteLength = some (.fail .slot) ∧
    enter h receiver args .length = some (.fail .slot) ∧
    enter h receiver args .tag = some (.returned .undef) := by
  simp only [enter,checkSlot,inspect,tag,missing,rejected_slot.mpr missing]
  all_goals repeat' first | apply And.intro | trivial

theorem comparison_first (invalid : comparatorOK h args = false) :
    enter h receiver args .comparator = some (.fail .comparator) := by
  rw [enter,invalid];rfl

theorem comparison_valid (valid : comparatorOK h args = true) :
    enter h receiver args .comparator = enter h receiver args .validate := by
  rw [enter,enter,valid];rfl

theorem getters_at_bounds (found : read h.slots receiver = some (i,v))
    (bad : (witness h.load i v).outOfBounds = true) :
    enter h receiver args .buffer = some (.returned (.object v.buffer)) ∧
    enter h receiver args .byteOffset = some (.returned (number 0)) ∧
    enter h receiver args .byteLength = some (.returned (number 0)) ∧
    enter h receiver args .length = some (.returned (number 0)) ∧
    enter h receiver args .tag = some (.returned (string v.element.name)) := by
  obtain ⟨len,bytes,offset⟩ := out_of_bounds bad
  simp only [enter,inspect,tag,found,len,bytes,offset]
  all_goals repeat' first | apply And.intro | trivial

theorem factory_first (invalid : h.constructible receiver = false) :
    enter h receiver args .from = some (.fail .constructor) ∧
    enter h receiver args .of = some (.fail .constructor) := by
  simp only [enter,factory,invalid];exact ⟨rfl,rfl⟩

theorem abstract_of (h : Store) (args : List V) :
    enter h (.object abstractId) args .of = some (.fail .abstractBody) := rfl

theorem abstract_from (empty : emptySource h args = true) :
    enter h (.object abstractId) args .from = some (.fail .abstractBody) := by
  rw [enter,empty];rfl

theorem generic_open (h : Store) (receiver : V) (args : List V) :
    enter h receiver args .generic = none := rfl

end JsProof.Test262.TypedArrayBrands
