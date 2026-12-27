import Test262PrimitiveConstructArgument

/-! NewTarget is checked before any operand conversion in both
intrinsics. The conversion continuation is arbitrary. This permits a
precise non-execution statement for a dormant user-defined method. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.PrimitiveConstruct
open Objects PrimitiveHome
open BigIntWidth (Fault Output)

abbrev Return := Output Objects.Value × Heap Unit
abbrev Conversion := Family → List Objects.Value → Heap Unit → Return

def enter (convert : Conversion) (f : Family) (newTarget : Option ObjectId)
    (args : List Objects.Value) (h : Heap Unit) : Return :=
  match newTarget with
  | some _ => (.error .typeError,h)
  | none => convert f args h

def execute (convert : Conversion) (f : Family) (prepared : Prepared) : Return :=
  match prepared.1 with
  | .ok args => enter convert f (some (address .current f.ctor)) args prepared.2
  | .error cause => (.error cause,prepared.2)

def fault (prepared : Prepared) : Fault :=
  match prepared.1 with
  | .ok _ => .typeError
  | .error cause => cause

theorem before_conversion (convert : Conversion) (f : Family)
    (id : ObjectId) (args : List Objects.Value) (h : Heap Unit) :
    enter convert f (some id) args h = (.error .typeError,h) := rfl

theorem ordinary_call (convert : Conversion) (f : Family)
    (args : List Objects.Value) (h : Heap Unit) :
    enter convert f none args h = convert f args h := rfl

theorem new_throws (convert : Conversion) (f : Family) (p : Prepared) :
    execute convert f p = (.error (fault p),p.2) := by
  rw [execute,fault]
  cases p.1 <;> rfl

theorem conversion_irrelevant (first second : Conversion) (f : Family) (p : Prepared) :
    execute first f p = execute second f p := by rw [new_throws,new_throws]

theorem argument_first (c : Conversion) (f : Family) (e : Fault) (h : Heap Unit) :
    execute c f (.error e,h) = (.error e,h) := rfl

def Throws (f : Family) (arg : Argument) (expected : Fault) :=
  Linked .current f ∧ HasConstruct (.intrinsic f) ∧
  ∃ p, Evaluated initial arg p ∧ ∀ convert, execute convert f p = (.error expected,p.2)

theorem throws_iff :
    (prepare initial arg).map fault = some expected ↔ Throws f arg expected := by
  constructor
  · intro ok
    cases prepared : prepare initial arg with
    | none => rw [prepared] at ok;cases ok
    | some p =>
      rw [prepared] at ok
      cases ok
      exact ⟨linked _ _,(reflects f).newTarget,p,prepare_iff.mp prepared,fun c => new_throws c f p⟩
  · rintro ⟨_,_,p,done,exec⟩
    have proof := exec (fun _ _ h => (.ok .undef,h))
    rw [new_throws] at proof
    rw [prepare_iff.mpr done]
    cases proof
    rfl

inductive Parent where
  | function | object | bigInt | symbol
  deriving Repr, Lean.ToExpr, DecidableEq

def Parent.slot : Parent → Slot
  | .function => .functionProto
  | .object => .objectProto
  | .bigInt => .proto
  | .symbol => .symbolProto

def Parent.id (p : Parent) := address .current p.slot

def Inherits (slot : Slot) (p : Parent) :=
  ∃ o parent, initial.node (address .current slot) = some o ∧
    initial.node p.id = some parent ∧ o.prototype = some p.id

theorem inherits_iff {slot : Slot} {p : Parent} :
    (contents .current slot).prototype = some p.id ↔ Inherits slot p := by
  constructor
  · intro proto
    exact ⟨_,_,stored _ _,stored .current p.slot,proto⟩
  · rintro ⟨o,_,read,_,proto⟩
    rw [stored] at read
    cases read
    exact proto

inductive Statement where
  | probe (family : Family) (answer : Bool)
  | prototype (family : Family) (parent : Parent)
  | construct (family : Family) (arg : Argument) (expected : Fault)
  deriving Repr, Lean.ToExpr

def Statement.check : Statement → Bool
  | .probe f b => decide (helper f = b)
  | .prototype f p => decide ((contents .current f.ctor).prototype = some p.id)
  | .construct _ arg e => decide ((prepare initial arg).map fault = some e)

def Statement.Holds : Statement → Prop
  | .probe f b => Reflects f ∧ b = true
  | .prototype f p => Linked .current f ∧ Inherits f.ctor p
  | .construct f arg e => Throws f arg e

theorem statement (s : Statement) (ok : s.check = true) : s.Holds := by
  cases s with
  | probe => exact helper_iff.mp (of_decide_eq_true ok)
  | prototype => exact ⟨linked _ _,inherits_iff.mp (of_decide_eq_true ok)⟩
  | construct => exact throws_iff.mp (of_decide_eq_true ok)

abbrev Program := List Statement

def check (p : Program) := p.all Statement.check
def Verified (p : Program) := BigIntMethod.Visits Statement.Holds p

theorem verified (ok : check p = true) : Verified p := BigIntMethod.all statement ok

end JsProof.Test262.PrimitiveConstruct
