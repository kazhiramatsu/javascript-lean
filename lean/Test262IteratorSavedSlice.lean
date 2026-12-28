import Test262IteratorSavedSliceSteps

/-!
Run the complete schedule for each member of the pinned helper family.
No observation can read a future saved value or mutate a prior result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorSavedSlice
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (State Memory Plan initial emitted cells concrete)
open IteratorStable (Rule Write Mutation)
open IteratorSearch (Edit argument start update)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)
open IteratorResizeCallback (normalize)
open IteratorResizeCallback.Read (same compare items)
open IteratorRegrow (Views)
open IteratorResizeSlice (Input Equal compareValues)
open IteratorStable (Action Part)


def blank : Name → Option α := fun _ => none

def ready (p : Script) :=
  p.setup.valid && p.declarations.isEmpty && legal blank p.actions

def verify (p : Script) :=
  ready p && IteratorStable.check (test p.setup.views) (IteratorStable.empty p.setup.initial) p.actions

def Performs (p : Script) (le : Bool) (e : Element) :=
  (∀ derived n, IteratorLocate.helper e derived n = some (emitted (format e).big n)) ∧
  Steps p.setup.views e le blank (IteratorStable.empty p.setup.initial)
    (extent e p.setup.initial zeros) p.actions

structure Passed (p : Script) : Prop where
  setup : p.setup.Ready
  only : p.declarations = []
  loop : ∀ le enabled, TypedArrayFamily.Visits (Performs p le) (ForOf.Resize.constructors enabled)

theorem sound {p : Script} (ok : verify p = true) : Passed p := by
  obtain ⟨first,checked⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨init,rule⟩ := Bool.and_eq_true_iff.mp first
  obtain ⟨good,empty⟩ := Bool.and_eq_true_iff.mp init
  have setup := IteratorStable.Setup.ready good
  refine ⟨setup,?_,fun le enabled => TypedArrayFamily.visits_iff.mpr ?_⟩
  · cases eq : p.declarations with
    | nil => rfl
    | cons => rw [eq] at empty;cases empty
  · intro e _
    exact ⟨IteratorLocate.helper_kind e,steps (IteratorStable.empty_image _ _ setup.size)
      (by intro x xs bad;cases bad) (fun _ _ => rfl) rule checked⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Script}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,parsed,sound ok⟩
end JsProof.Test262.IteratorSavedSlice
