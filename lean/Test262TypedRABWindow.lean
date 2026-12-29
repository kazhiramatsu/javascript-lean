import Test262TypedRABWindowSteps

/-!
For each enabled constructor and each byte order, require the complete
source schedule. The helper performs the same MayNeedBigInt conversion
for all subclasses.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABWindow
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open TypedArrays.Window (Method Span)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region Name owner extent)
open IteratorRegrow (Views)
open IteratorResizeCallback (atIndex concrete projected normalize emitted cells)
open IteratorStable (Module Action Part Grammar)
open KeyedTable.Read (take text word datum Reader number)
open IteratorResize.Read (nat name throwing)
open TypedSpeciesDefault (fresh)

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
      (fun _ => .empty) rule checked⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Script}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,parsed,sound ok⟩
end JsProof.Test262.TypedRABWindow
