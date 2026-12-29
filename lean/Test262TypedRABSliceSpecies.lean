import Test262TypedRABSliceBytes

/-!
Run the existing TypedArraySpeciesCreate → refresh machine. Keep
the source and fresh result capacities distinct. On non-empty requests,
the reload must consult the source capacity after the callback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSlice
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Window (Request Method Span Prepared)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region owner extent)
open IteratorResizeCallback (State Memory cells normalize emitted)
open IteratorSearch (Edit start update argument)
open ArrayEdit (relative)
open ArraySearch (truncate)

open TypedArrays.Window (Refreshed FreshCopy cloneFresh)
open TypedArrays.Transfer (lane)
open TypedRABWindow (Choice Output Equal Compared)
open TypedSpeciesDefault (fresh fresh_length)
open TypedRABCallback (Creates creates choose validated)
open TypedRABSpan (Side Effect)
open IteratorResizeSlice (seed Stored)

open TypedArrays.Species (Produced)
open TypedArrays.Window (Invoked reload)
open TypedRABCallback (source home selected)
open TypedSpecies (resultId outputBuffer)

def factory (e : Element) (n bytes : Nat) : TypedArrays.Species.Ops TypedSpecies.State :=
  {TypedSpeciesDefault.returned 2 (.size n) (fresh e n) id with
    load := fun _ i => .live (if i = 0 then bytes else n*e.bytes)}

def current (r : Region) (e : Element) (b : Block) := source (r.record e b)

theorem made (r : Region) (e : Element) (b t : Block) (n : Nat) (d : Bool) :
    Produced (factory e n t.size) (current r e b) (.size n) (home d)
      (.normal (fresh e n),selected d) := by
  refine .normal (choose d).1 (.normal (a:=.object resultId) (t:=selected d) ?_ ?_)
  · change (if 2 = 2 ∧ TypedArrays.Species.Arguments.size n = .size n then _ else _) = _
    rw [ite_eq_left ⟨rfl,rfl⟩];rfl
  · refine Prod.ext (TypedArrays.Species.validated.mpr
      ⟨?_,⟨⟨n,fresh_length e n,Nat.le_refl _⟩,rfl⟩⟩) rfl
    let f : TypedArrays.Fixed := ⟨resultId,outputBuffer,e,n⟩
    exact f.validated rfl rfl

def recheck (r : Region) (a : Span) (s : Buffer) : Option Nat :=
  if a.count = 0 then some 0 else r.length s.size

def verdict (r : Region) (a : Span) (e : Element) (t : Block) :
    Option Nat → Objects.Completion TypedArrays.Window.Transfer
  | none => .typeError
  | some n =>
    let dst := fresh e a.count
    if a.count = 0 then .normal (.empty dst)
    else .normal (.copy dst (current r e t) a.first (a.clipped n).count)

theorem reloaded {s : Buffer} {e : Element} {le : Bool} {t : Block}
    (image : Image e le s t) (r : Region) (a : Span) (b : Block) (d : Bool) :
    Refreshed ((factory e a.count t.size).load (selected d))
      (current r e b) a (fresh e a.count) (verdict r a e t (recheck r a s)) := by
  rw [recheck]
  by_cases zero : a.count = 0
  · rw [ite_eq_left zero,verdict,ite_eq_left zero]
    exact .skip zero
  · rw [ite_eq_right zero]
    have n := Nat.pos_of_ne_zero zero
    have len : (reload ((factory e a.count t.size).load (selected d))
        (current r e b)).length = r.length s.size := IteratorResize.measured image
    cases now : r.length s.size with
    | none =>
      exact .invalid n (TypedArrays.Window.missing_length.mp (len.trans now))
    | some k =>
      rw [verdict,ite_eq_right zero]
      exact .bytes n (len.trans now)

theorem invoked {s : Buffer} {e : Element} {le : Bool} {t : Block}
    (image : Image e le s t) (r : Region) (a : Span) (b : Block) (d : Bool) :
    Invoked (factory e a.count t.size) (current r e b) a (home d)
      (verdict r a e t (recheck r a s),selected d) :=
  .normal (made r e b t _ d) ⟨reloaded image r a b d,rfl⟩
end JsProof.Test262.TypedRABSlice
