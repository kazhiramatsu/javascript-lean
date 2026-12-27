import Test262CompoundPrivateSlots

/-!
The only operation results abstracted here are primitive values
immediately discarded by a failing PrivateSet. A method object and a
number use the unmodified function conversion path. Number powers can
be implementation-approximated. Neither result is fixed by the checker.
The execution theorem quantifies over every possible primitive.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundPrivate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Compound (Operator Binary)
open Classes (Memory Address Slot)

inductive ResultKind where
  | known (value : Datum)
  | arbitrary
  deriving Repr

def ResultKind.select (possible : Datum) : ResultKind → V
  | .known x => .primitive x
  | .arbitrary => .primitive possible

def binary (h : HeapState) (a : Address) (op : Binary) (old rhs : V) :
    Option ResultKind := do
  match old,rhs with
  | .object i,.primitive (.number _) =>
    let some (.method id) := Classes.findSlot h a | none
    guard (i == id && (Classes.lookup i h.extra.functions).isSome)
    return .arbitrary
  | .primitive (.number _),.primitive (.number _) =>
    if op = .exp then return .arbitrary
  | .primitive _,.primitive _ => pure ()
  | _,_ => none
  let .normal (.primitive d) ← Compound.compute op old rhs | none
  return .known d

def operation (h : HeapState) (a : Address) (old : V) (rhs : Datum) :
    Operator → Option ResultKind
  | .binary op => binary h a op old (.primitive rhs)
  | _ => some (.known rhs)

def Argument.eval (h : HeapState) : Argument → Outcome Memory V
  | .literal d => (.normal (.primitive d),h)
  | .forbidden message => (Classes.throwHarness h message).map Value.primitive

def get (h : HeapState) (a : Address) : Option (Outcome Memory (Address × V)) :=
  (read h a).map fun out => out.map fun v => (a,v)

def Program.actions (a : Address) (possible : Datum) (p : Program) :
    Objects.Compound.Actions Memory Address Address where
  resolve h := some (.normal a,h)
  read := get
  rhs h _ := some (p.arg.eval h)
  apply h op old rhs := do return (.normal ((← binary h a op old rhs).select possible),h)
  write := write p.member

def store (p : Program) (h : HeapState) (a : Address) : ResultKind → Option (Outcome Memory V)
  | .known d => Objects.Compound.store (p.actions a .undef) h a (.primitive d)
  | .arbitrary => if blocked h a then some (.typeError,h) else none

def Program.evaluate (a : Address) (h : HeapState) (p : Program) : Option (Outcome Memory V) := do
  let (.normal old,t) ← read h a | none
  if p.op.skip old then return (.normal old,t)
  let .literal rhs := p.arg | none
  let result ← operation t a old rhs p.op
  store p t a result

theorem store_all {p : Program} {h : HeapState} {a : Address} {kind : ResultKind}
    {out : Outcome Memory V} (ok : store p h a kind = some out) (possible : Datum) :
    Objects.Compound.Stored (p.actions a possible) h a (kind.select possible) out := by
  cases kind with
  | known d =>
    exact (Objects.Compound.store_iff (a := p.actions a possible)).mp ok
  | arbitrary =>
    rw [store] at ok
    split at ok
    next yes => cases ok; exact .failed (blocked_write yes)
    next no => cases ok

theorem erased_result {p : Program} {h : HeapState} {a : Address} {out : Outcome Memory V}
    (ok : store p h a .arbitrary = some out) :
    blocked h a = true ∧ out = (.typeError,h) ∧
      ∀ value, write p.member h a (.primitive value) = some (.typeError,h) := by
  rw [store] at ok
  split at ok
  next yes => cases ok; exact ⟨yes,rfl,fun _ => blocked_write yes⟩
  next no => cases ok
end JsProof.Test262.CompoundPrivate
