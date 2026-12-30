import ObjectRegExpLegacyAccess

/-! Typed internal slots are separate from ordinary properties.
The empty sentinel after invalidation differs from a valid empty
string. The ToString operation may update both slots and outside
state before returning or throwing. Only a valid receiver reaches it. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpLegacyAccess
open Values (Text)

structure State (S : Type) where
  external : S
  slots : Slot → Option Text

def initial (external : S) : State S := ⟨external,fun _ => some []⟩
def invalid (s : State S) : State S := {s with slots := fun _ => none}

abbrev World (S : Type) := Heap (State S)
abbrev Convert (S : Type) := World S → Value → Outcome (State S) Text

variable {S : Type} {home : ObjectId} {r : Value} {n : Name} {h t : World S}
  {args : List Value} {cast : Convert S}

def assign (h : World S) (s : Text) : World S :=
  let update (k : Slot) := if k = .field .input then some s else h.extra.slots k
  {h with extra := {h.extra with slots := update}}

def read (home : ObjectId) (n : Name) (r : Value) (h : World S) : Outcome (State S) Value :=
  if r = .object home then
    match h.extra.slots n.slot with
    | none => (.typeError,h)
    | some s => (.normal (.primitive (.text s)),h)
  else (.typeError,h)

def arg : List Value → Value
  | [] => .undef
  | v :: _ => v

def write (home : ObjectId) (cast : Convert S) (r : Value)
    (args : List Value) (h : World S) : Outcome (State S) Value :=
  if r = .object home then
    match cast h (arg args) with
    | (.typeError,t) => (.typeError,t)
    | (.throwValue e,t) => (.throwValue e,t)
    | (.normal s,t) => (.normal .undef,assign t s)
  else (.typeError,h)

def call (home : ObjectId) (cast : Convert S) : Calls (State S) := fun id r args h =>
  match dispatch id with
  | some (.getter n) => read home n r h
  | some (.setter _) => write home cast r args h
  | none => (.typeError,h)

theorem getter_call : call home cast n.getter r args h = read home n r h := by
  rw [call,dispatched]

theorem setter_call (short : Bool) :
    call home cast (setterId short) r args h = write home cast r args h := by
  rw [call,assigned]

theorem wrong_get (ne : r ≠ .object home) :
    call home cast n.getter r args h = (.typeError,h) := by
  rw [getter_call,read,ite_eq_right ne]

theorem wrong_set (ne : r ≠ .object home) (short : Bool) :
    call home cast (setterId short) r args h = (.typeError,h) := by
  rw [setter_call,write,ite_eq_right ne]

theorem value (known : h.extra.slots n.slot = some s) :
    call home cast n.getter (.object home) args h = (.normal (.primitive (.text s)),h) := by
  rw [getter_call,read,ite_eq_left rfl,known]

theorem invalidated (empty : h.extra.slots n.slot = none) :
    call home cast n.getter (.object home) args h = (.typeError,h) := by
  rw [getter_call,read,ite_eq_left rfl,empty]

theorem changed (short : Bool) (ok : cast h (arg args) = (.normal s,t)) :
    call home cast (setterId short) (.object home) args h = (.normal .undef,assign t s) := by
  rw [setter_call,write,ite_eq_left rfl,ok]

theorem thrown (short : Bool) (ok : cast h (arg args) = (.throwValue e,t)) :
    call home cast (setterId short) (.object home) args h = (.throwValue e,t) := by
  rw [setter_call,write,ite_eq_left rfl,ok]

theorem conversion_error (short : Bool) (ok : cast h (arg args) = (.typeError,t)) :
    call home cast (setterId short) (.object home) args h = (.typeError,t) := by
  rw [setter_call,write,ite_eq_left rfl,ok]

theorem frame (h : World S) (s : Text) :
    (assign h s).nodes = h.nodes ∧ (assign h s).extra.external = h.extra.external ∧
    ∀ slot, slot ≠ Slot.field .input → (assign h s).extra.slots slot = h.extra.slots slot :=
  ⟨rfl,rfl,fun _ ne => ite_eq_right ne⟩

theorem same_slot (f : Field) (b c : Bool) :
    read home (.field f b) r h = read home (.field f c) r h := rfl

theorem both_inputs (short : Bool) :
    call home cast (Name.field .input short).getter (.object home) []
      (assign h s) = (.normal (.primitive (.text s)),assign h s) :=
  value rfl

end JsProof.Objects.RegExpLegacyAccess
