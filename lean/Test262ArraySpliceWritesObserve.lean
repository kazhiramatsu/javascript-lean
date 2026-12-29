import Test262ArraySpliceWritesCut
import Test262ArrayFlatObserve

/-!
The ordinary observation distinguishes own data from inherited
slots after deletion. Successful enumeration uses the existing
for-in cursor, including shadow suppression. A second source form
compares the complete actual push history with a fresh literal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySpliceWrites
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open IteratorCells (State Memory plain literal)
open IteratorCells.Id (source arrayProto arrayCtor root)
open ArrayThis.Read (eq3 returned bool)
open ArrayThis (checkedField checked_get)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open Test262.ArrayFlat (Reads)

def Ordinary.values (p : Ordinary) (t : Memory) (i : Nat) :=
  checkedField t source lengthKey (num 3) &&
  checkedField t source (indexKey 0) (.primitive (.text p.afterFirst)) &&
  checkedField t source (indexKey 1) (.primitive (.text p.afterSecond)) &&
  checkedField t source (indexKey 2) (.primitive (.text p.afterThird)) &&
  checkedField t i (indexKey 0) (.primitive (.text p.deleted)) &&
  checkedField t i lengthKey (num 1)

def Ordinary.ValuesRead (p : Ordinary) (t : Memory) (i : Nat) :=
  Reads t source lengthKey (num 3) ∧
  Reads t source (indexKey 0) (.primitive (.text p.afterFirst)) ∧
  Reads t source (indexKey 1) (.primitive (.text p.afterSecond)) ∧
  Reads t source (indexKey 2) (.primitive (.text p.afterThird)) ∧
  Reads t i (indexKey 0) (.primitive (.text p.deleted)) ∧ Reads t i lengthKey (num 1)

theorem Ordinary.read {p : Ordinary} {t i} (ok : p.values t i = true) : p.ValuesRead t i := by
  simp only [values,Bool.and_eq_true] at ok
  exact ⟨checked_get ok.1.1.1.1.1,checked_get ok.1.1.1.1.2,checked_get ok.1.1.1.2,
    checked_get ok.1.1.2,checked_get ok.1.2,checked_get ok.2⟩

def Ordinary.flags (p : Ordinary) (t : Memory) (i : Nat) : Option Memory := do
  guard (p.values t i)
  let u ← ArrayCreated.loop t i (ascii "0")
  let a ← ArrayDelete.write u i 0 (num p.update)
  guard (checkedField a i (indexKey 0) (num p.expected))
  let b ← ArrayDelete.erase a i 0
  guard (checkedField b i (key "hasOwnProperty") (.object ArrayHolder.ownId))
  let o ← b.node i
  guard (decide (ArrayCreated.own o (ascii "0") = p.owns))
  guard (decide (o.own (indexKey 0) = none))
  guard (checkedField b i (indexKey 0) (.primitive (.text p.inherited)))
  return b

def Ordinary.Flags (p : Ordinary) (t : Memory) (i : Nat) (b : Memory) :=
  p.ValuesRead t i ∧ ArrayCreated.Observed t i (ascii "0") ∧
  ∃ a o, ArrayDelete.Written t i 0 (num p.update) a ∧
    Reads a i (indexKey 0) (num p.expected) ∧
    Deletion.Removed a i (indexKey 0) (.normal true,b) ∧
    Reads b i (key "hasOwnProperty") (.object ArrayHolder.ownId) ∧
    b.node i = some o ∧ o.own (indexKey 0) = none ∧
    OwnCheck.Probe.Checked ArrayHolder.conversion Symbols.Constant.toPrimitive.id
      (fun _ _ => true) .hasOwnProperty (.object i) (.primitive (.text (ascii "0"))) b
        (.normal (flag p.owns),b) ∧
    Reads b i (indexKey 0) (.primitive (.text p.inherited))

theorem Ordinary.observed {p : Ordinary} {t b i} (ok : p.flags t i = some b) :
    p.Flags t i b := by
  obtain ⟨_,reads,rest⟩ := unpack ok
  obtain ⟨u,examined,rest⟩ := unpack rest
  obtain ⟨a,wrote,rest⟩ := unpack rest
  obtain ⟨_,current,rest⟩ := unpack rest
  obtain ⟨z,erased,rest⟩ := unpack rest
  obtain ⟨_,method,rest⟩ := unpack rest
  obtain ⟨o,node,rest⟩ := unpack rest
  obtain ⟨_,eq,rest⟩ := unpack rest
  obtain ⟨_,missing,rest⟩ := unpack rest
  obtain ⟨_,inherited,done⟩ := unpack rest
  cases done
  obtain ⟨rfl,enumerated⟩ := ArrayCreated.enumerated examined
  have result := ArrayCreated.own_call node (ascii "0")
  rw [of_decide_eq_true (guarded eq)] at result
  exact ⟨read (guarded reads),enumerated,a,o,ArrayDelete.written wrote,
    checked_get (guarded current),(ArrayDelete.erased erased).2,checked_get (guarded method),
    node,of_decide_eq_true (guarded missing),result,checked_get (guarded inherited)⟩

def Trapped.expectedArray (p : Trapped) :=
  literal (p.expected.map fun s => some (.text s))

def Trapped.check (p : Trapped) (h : Memory) :=
  let (i,t) := h.allocate p.expectedArray
  Test262.ArrayFlat.compare t (.object i) (.object journal)

def Trapped.Compared (p : Trapped) (h : Memory) :=
  ∃ i t, h.allocate p.expectedArray = (i,t) ∧
    Test262.ArrayFlat.EqualElements t (.object i) (.object journal)

theorem Trapped.compared {p : Trapped} {t : Memory} (ok : p.check t = true) :
    p.Compared t :=
  ⟨_,_,rfl,Test262.ArrayFlat.compared ok⟩

end JsProof.Test262.ArraySpliceWrites
