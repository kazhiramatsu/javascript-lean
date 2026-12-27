import Test262CompoundPrivateInstall

/-!
PrivateGet and PrivateSet from §§7.3.30–31. Extend a primitive-only
read with the method object itself. Getter calls and writes to private
fields reuse the ordinary class machine, including accessors.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundPrivate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Compound (Operator Binary)
open Classes (Memory Address Slot)

def inert : Calls Memory := fun _ _ _ h => (.throwValue .undef,h)

def setFlag (h : HeapState) (receiver : ObjectId) : Option Classes.Computed := do
  let done ← set inert h receiver (key "setterWasCalled") (flag true) (.object receiver) h.nodes.length
  return (Objects.Compound.setResult true done).map (fun _ => .undef)

def setter (m : Member) (a : Address) : Classes.Apply := fun id receiver arg h => do
  if let .signal _ := m then
    let some (.accessor _ s) := Classes.findSlot h a | none
    guard (decide (id = s ∧ receiver = a.receiver))
    return ← setFlag h receiver
  applyCode id receiver arg h

def read (h : HeapState) (a : Address) : Option (Outcome Memory V) :=
  match Classes.findSlot h a with
  | some (.method id) => some (.normal (.object id),h)
  | _ => (Classes.privateRead applyCode h a).map fun out => out.map Value.primitive

def write (m : Member) (h : HeapState) (a : Address) : V → Option (Outcome Memory Unit)
  | .primitive d => (Classes.privateWrite (setter m a) h a d).map fun out => out.map (fun _ => ())
  | _ => none

def blocked (h : HeapState) (a : Address) : Bool :=
  match Classes.findSlot h a with
  | some (.method _) | some (.getter _) => true
  | _ => false

variable {h : HeapState} {a : Address} {i : ObjectId} {m : Member} {d old : Datum}

theorem read_method (slot : Classes.findSlot h a = some (.method i)) :
    read h a = some (.normal (.object i),h) := by
  rw [read,slot]

theorem read_data (slot : Classes.findSlot h a = some (.field d)) :
    read h a = some (.normal (.primitive d),h) := by
  rw [read,slot,Classes.privateRead,slot]; rfl

theorem data_written (slot : Classes.findSlot h a = some (.field old)) :
    write m h a (.primitive d) = some (.normal (),Classes.putSlot h a (.field d)) ∧
      Classes.findSlot (Classes.putSlot h a (.field d)) a = some (.field d) := by
  rw [write,Classes.privateWrite,slot]
  exact ⟨rfl,Classes.find_put ..⟩

theorem blocked_write (slot : blocked h a = true) :
    write m h a (.primitive d) = some (.typeError,h) := by
  rw [blocked] at slot
  rw [write,Classes.privateWrite]
  cases found : Classes.findSlot h a with
  | none => rfl
  | some entry => rw [found] at slot; cases entry <;> first | rfl | cases slot

theorem signal_write {s : ObjectId} {t : HeapState}
    (accessor : Classes.findSlot h a = some (.accessor i s))
    (set : Set inert h a.receiver (key "setterWasCalled") (flag true) (.object a.receiver)
      h.nodes.length (.normal true,t)) :
    write (.signal old) h a (.primitive d) = some (.normal (),t) := by
  rw [write,Classes.privateWrite,accessor]
  dsimp only [setter]
  rw [accessor]
  dsimp only [setFlag]
  rw [set_iff.mp set,decide_eq_true (show s = s ∧ a.receiver = a.receiver from ⟨rfl,rfl⟩)]
  rfl

theorem getter_pair {s : ObjectId} (slot : Classes.findSlot h a = some (.accessor i s)) :
    read h a = (applyCode i a.receiver .undef h).map (fun out => out.map Value.primitive) := by
  rw [read,slot,Classes.privateRead,slot]
end JsProof.Test262.CompoundPrivate
