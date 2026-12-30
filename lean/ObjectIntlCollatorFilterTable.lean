import ObjectIntlCollatorFilter
import ObjectEnumerateFirst
import ObjectIntlDigitsAccess

/-!
Build the literal containing the four expected result arrays. Use the
object enumeration operation, not dictionary iteration or sorting of the
property names. Reading the selected expectation uses ordinary Get.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CollatorFilter
open Values (Text)
open Options (field ascii)
open CollatorData (values)
open ArrayCallback.Dense (buffer)
open Enumerate (ordinary stringsOf Created Enumerates)
set_option exponentiation.threshold 4096

structure Table where
  base : List Text
  accent : List Text
  casing : List Text
  variant : List Text
  deriving Lean.ToExpr, Repr

def Table.get (t : Table) : Level → List Text
  | .base => t.base
  | .accent => t.accent
  | .casing => t.casing
  | .variant => t.variant

def Level.index : Level → Nat
  | .base => 2
  | .accent => 3
  | .casing => 4
  | .variant => 5

def fields : Object :=
  Digits.Access.literal (levels.map fun k => (k.name,.object k.index))

def memory (t : Table) : Heap Unit :=
  ⟨{}::fields::levels.map (fun k => buffer none (values (t.get k))),()⟩

def names := levels.map fun k => Compare.text (ascii k.name)
theorem order : stringsOf true fields = names := rfl

def Enumerated (t : Table) :=
  ∀ (f : Arrays.Factory Unit) call box,
    ∃ out i, Enumerates (ordinary f call box) (memory t) .names (.object 1) out ∧
      out.result = .normal i ∧ Created f (memory t) names i out.heap

theorem enumerated (t : Table) : Enumerated t := by
  intro f call box
  have node : (memory t).node 1 = some fields := rfl
  exact Enumerate.names_created node (by rw [order];decide) f call box

structure Fetched (t : Table) (k : Level) : Prop where
  get : ∀ call, Get call (memory t) 1 (field k.name) (.object 1) 1
    (.normal (.object k.index),memory t)
  entries : CollatorSort.View (memory t) k.index (values (t.get k))

theorem fetched {t : Table} {k} (small : (t.get k).length ≤ Arrays.maxLength) : Fetched t k := by
  have node : (memory t).node 1 = some fields := rfl
  have own : fields.own (field k.name) = some (.fresh (.object k.index)) := by
    cases k <;> rfl
  have items : (memory t).node k.index = some (buffer none (values (t.get k))) := by
    cases k <;> rfl
  have bound : (values (t.get k)).length ≤ Arrays.maxLength := by
    rw [values,List.length_map];exact small
  exact ⟨fun _ => ⟨_,.own node own,.data⟩,CollatorSort.bufferView items bound⟩

end JsProof.Objects.Intl.CollatorFilter
