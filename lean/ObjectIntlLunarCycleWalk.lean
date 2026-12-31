import ObjectIntlLunarCycleYear
import ObjectArrayDenseIncludes

/-!
Build the dense result heap from the partition and expose the
property reads for each indexed callback. Includes uses SameValueZero
on the entire candidate string.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LunarCycle
open Values (Text)
open Options (ascii)
open NumberSpan (Item refs textValue render)
open TemporalWall (part heap)

open ArrayCallback.Dense (ops request executes events buffer)
open ArrayJoin (item)
open DateFraction (inspect)
open Options (field)

structure Walk (xs : List Item) : Prop where
  calls : ∀ (cb : Calls Unit) fn,
    ArrayCallback.Executes (ops cb fn (fun _ => true)) (heap false xs)
      (request 0 fn) ⟨.normal .undef,heap false xs,events 0 fn 0 (refs 1 xs)⟩
  fields : ∀ i p, item xs i = some p →
    TemporalWall.Binding (heap false xs) false i p ∧
      inspect (heap false xs) (1+i) (field "value") (textValue p.value)

theorem walk {xs : List Item} (small : xs.length ≤ Arrays.maxLength) : Walk xs := by
  have length : (refs 1 xs).length ≤ Arrays.maxLength := by rw [NumberSpan.count]; exact small
  refine ⟨fun cb fn => ?_,fun i p hit => TemporalWall.bound hit small false⟩
  have node : (heap false xs).node 0 = some (buffer none (refs 1 xs)) := rfl
  exact executes cb fn node length (by rw [Values.checked_all]; intros; rfl)

def Listed (xs : List Text) (s : Text) :=
  ∀ (cb : Calls Unit) (h : Heap Unit) i, h.node i = some (buffer none (xs.map textValue)) →
    ArraySearch.invoke (ArrayCallback.Dense.base cb) h
      (ArraySearch.Dense.request i (textValue s)) xs.length =
      some (.normal (.primitive (.flag true)),h)

theorem listed {xs : List Text} {s} (small : xs.length ≤ Arrays.maxLength)
    (yes : ArraySearch.Dense.found (textValue s) (xs.map textValue) = true) :
    Listed xs s := by
  intro cb h i node
  have fit : (xs.map textValue).length ≤ Arrays.maxLength := by rw [List.length_map];exact small
  have step := ArraySearch.Dense.includes cb (textValue s) node fit
  rw [List.length_map,yes] at step
  exact step

end JsProof.Objects.Intl.LunarCycle
