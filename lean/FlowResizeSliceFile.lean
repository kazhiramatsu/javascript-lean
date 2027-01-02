import FlowResizeSlicePath

/-! Bind every independently parsed slice fragment to the execution
of its full query sequence on all requested receiver kinds. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.ResizeSlice
open TypedArrayFamily (Visits visits_iff)
open Objects.TypedArrays (Element)
open TypedRABSlice (Piece)
open TypedResizeComposition (snapshot snapshot_iff)
open DataViewFlow (Trace)
variable {c : Piece} {le : Bool} {e : Element} {p : TypedRABSlice.Program} {b : Objects.Resizable.Block}

structure Execution (p : Piece) (e : Element) (le : Bool) (b : Objects.Resizable.Block) : Prop where
  initial : (p.view.view e).offset % e.bytes = 0 ∧ (p.view.view e).Fits (p.size*e.bytes)
  writes : Seed e le p.size p.writes b
  image : Trace (snapshot e le p.buffer b) () () ()
  calls : p.checks ≠ [] ∧ Finished p e le p.buffer b p.checks

theorem execution_iff : Execution c e le b ↔ TypedRABSlice.Execution c e le b :=
  ⟨fun h => ⟨h.initial,seed_iff.mp h.writes,snapshot_iff.mp h.image,h.calls.1,steps_iff.mp h.calls.2⟩,
   fun h => ⟨h.initial,seed_iff.mpr h.writes,snapshot_iff.mpr h.image,h.calls.1,steps_iff.mpr h.calls.2⟩⟩

def Ran (c : Piece) (le : Bool) (e : Element) := ∃ b, Execution c e le b

theorem ran_iff : Ran c le e ↔ TypedRABSlice.Ran c le e :=
  exists_congr fun _ => execution_iff

def Passed (p : TypedRABSlice.Program) :=
  p.cases ≠ [] ∧ ∀ c ∈ p.cases, ∀ le enabled, Visits (Ran c le) (ForOf.Resize.constructors enabled)

theorem passed_iff : Passed p ↔ TypedRABSlice.Passed p :=
  and_congr Iff.rfl (forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ =>
      ⟨fun h => visits_iff.mpr fun e m => ran_iff.mp (visits_iff.mp h e m),
       fun h => visits_iff.mpr fun e m => ran_iff.mpr (visits_iff.mp h e m)⟩)

def Pass (strict : Bool) (effective : String) :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ IteratorFragments.Spells TypedRABSlice.read true items source ∧
    TypedRABSlice.grouped items = some p ∧ Passed p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedRABSlice.Staged.Pass strict effective :=
  ⟨fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mp ok⟩,
    fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mpr ok⟩⟩

theorem passBoth {src pre source : String} (cert : TypedRABSlice.Staged.Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TypedRABSlice.Staged.passBoth cert bind comment strict)

end JsProof.Test262.ResizeSlice
