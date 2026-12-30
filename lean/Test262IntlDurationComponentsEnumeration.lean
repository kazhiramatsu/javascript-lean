import Test262IntlDurationComponentsUnits
import ObjectForInWalk
import ObjectArrayLiteralIterator

/-!
An unmodified ordinary duration record determines the for-in key order. The output and the formatter objects are outside this projection. The separate base-style array is dense. Each assignment mutates the same options object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationComponents
open Values Objects


open Intl.Duration Intl.Duration.Render
open Intl.Digits.Access (literal Entries walk plain)
open IntlDurationPattern (data value)
open Intl.Options (field ascii)

def labels := Styles.ordered.map (fun k => ascii k.name)

def state (xs : Entries) : Store := ⟨[{},literal xs],()⟩

def checkEnumeration (d : Fields) :=
  match ForIn.run ForIn.still 18 (state (data d)) (ForIn.start 1) with
  | some (names,_) => Cells.pairs Cells.units names labels
  | none => false

def Enumerated (d : Fields) :=
  ForIn.Walk ForIn.still (state (data d)) (ForIn.start 1) labels (state (data d))

theorem enumerated {d} (ok : checkEnumeration d = true) : Enumerated d := by
  rw [checkEnumeration] at ok
  cases h : ForIn.run ForIn.still 18 (state (data d)) (ForIn.start 1) with
  | none => rw [h] at ok;cases ok
  | some out =>
    obtain ⟨names,t⟩ := out
    rw [h] at ok
    have same : names = labels := Cells.pairs_eq Cells.units_eq ok
    have walked := ForIn.sound h
    rw [walked.unchanged,same] at walked
    exact walked

theorem shortened (k : Axis) :
    (ascii k.name).take ((ascii k.name).length-1) = ascii (singular k) ∧
    0 < (ascii k.name).length ∧ (ascii k.name).length ≤ 2^53 := by
  cases k <;> decide +kernel

def entries (m : StyleMap) : Entries := m.map (fun p => (p.1.name,Styles.text p.2.name))
def assigned (xs : Entries) (f : Styles.Form) := xs ++ [("style",Styles.text f.name)]

def Changed (xs : Entries) (f : Styles.Form) :=
  ∀ c, Set c (state xs) 1 (field "style") (Styles.text f.name) (.object 1) 2
    (.normal true,state (assigned xs f))

theorem openOptions (xs : Entries) : (literal xs).extensible = true := by
  have same : ∀ o, (xs.foldl Intl.Digits.Access.put o).extensible = o.extensible := by
    induction xs with
    | nil => intro _;rfl
    | cons p ps ih => intro o;rw [List.foldl_cons,ih];rfl
  exact same _

theorem lastPut (xs : Entries) (o : Object) (p : String × Objects.Value) :
    (xs ++ [p]).foldl Intl.Digits.Access.put o =
      Intl.Digits.Access.put (xs.foldl Intl.Digits.Access.put o) p := by
  induction xs generalizing o with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem update (xs : Entries) (f : Styles.Form) : Changed xs f := by
  intro call
  have receiver : (state xs).node 1 = some (literal xs) := rfl
  have root : (state xs).node 0 = some {} := rfl
  have next : state (assigned xs f) = (state xs).setNode 1
      ((literal xs).put (field "style") (.fresh (Styles.text f.name))) := by
    rw [state,assigned,Intl.Digits.Access.literal,lastPut]
    rfl
  rw [next]
  rcases (plain xs).2 (field "style") with missing | ⟨old,found⟩
  · exact ⟨_,.parent receiver missing (plain xs).1 (.missing root rfl rfl),
      .absent (.create receiver missing (openOptions xs))⟩
  · exact ⟨_,.own receiver found,.data (.replace receiver found)⟩

def bases := Styles.ordinary.map (fun f => Styles.text f.name)
def array : Store := ⟨[{},ArrayJoin.Dense.array id bases],()⟩

theorem forOf : Arrays.literal none (bases.map some) = array.node 1 ∧
    Intl.ResultTable.Readable array 1 bases :=
  ⟨by kernel_rfl,Iteration.Indexed.Literal.dense _ (show array.node 1 =
    some (ArrayJoin.Dense.array id bases) from rfl) (by decide)⟩

end JsProof.Test262.IntlDurationComponents
