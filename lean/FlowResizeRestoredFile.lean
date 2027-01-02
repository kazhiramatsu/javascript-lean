import FlowResizeRestoredCycle
import FlowResizeLengthCreate

/-! Validate the fixed-length view, then select the loop matching
the parsed file. Both branches quantify over all enabled constructors
and both byte orders. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeRestored
open TypedRABRestored (snap layout state fresh opening value)
open Objects (Heap)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Objects.Assign (indexKey)
open ForOf.Resize (scalar)
open TypedArrayIndex (Snapshot)
open Flow.Linear (Code machine effect require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {S : Type} {e : Element} {le live : Bool} {a : Snapshot} {x : Objects.Value}
  {n m k i v : Nat} {b s t u : Block} {f : Nat → Nat} {p : TypedRABRestored.Program}
open TypedRABRestored (lexAll Tokens parse verify)
open TypedArrayFamily (Visits visits_iff)

def Made (p : TypedRABRestored.Program) (e : Element) (le : Bool) :=
  Trace (ResizeLength.build ⟨0,some p.length⟩ e (p.length*e.bytes) false 0 1)
    () (.ok (snap e le p.length (fresh e p.length p.limit)).record) ()

theorem made_iff : Made p e le ↔ Objects.TypedArrays.Region.Constructed
    (opening e p.length (p.length*e.bytes)) 1 ()
    (.ok (snap e le p.length (fresh e p.length p.limit)).record,()) :=
  ResizeLength.build_iff (s:=⟨0,some p.length⟩) (e:=e) (n:=p.length*e.bytes)
    (fixed:=false) (id:=0)

structure Completed (p : TypedRABRestored.Program) (le : Bool) (e : Element) : Prop where
  width : TypedGetterComposition.Metadata e "BYTES_PER_ELEMENT" (TypedArrayBrands.number e.bytes)
  capacity : p.length * e.bytes ≤ (fresh e p.length p.limit).maximum
  exact : p.limit * e.bytes ≤ 32768
  view : Made p e le
  actions : match p.write with
    | some v => ∃ b s t u, Contents e le p.length p.limit p.keep v b s t u
    | none => ∃ s t u, Presence e le p.length p.limit p.keep s t u

theorem completed_iff : Completed p le e ↔ TypedRABRestored.Completed p le e := by
  constructor
  · intro h
    refine ⟨TypedGetterComposition.width_iff.mp h.width,h.capacity,h.exact,made_iff.mp h.view,?_⟩
    have a := h.actions
    cases out : p.write <;> rw [out] at a
    · obtain ⟨s,t,u,run⟩ := a
      exact ⟨s,t,u,presence_iff.mp run⟩
    · obtain ⟨b,s,t,u,run⟩ := a
      exact ⟨b,s,t,u,contents_iff.mp run⟩
  · intro h
    refine ⟨TypedGetterComposition.width_iff.mpr h.width,h.capacity,h.exact,made_iff.mpr h.view,?_⟩
    have a := h.actions
    cases out : p.write <;> rw [out] at a
    · obtain ⟨s,t,u,run⟩ := a
      exact ⟨s,t,u,presence_iff.mpr run⟩
    · obtain ⟨b,s,t,u,run⟩ := a
      exact ⟨b,s,t,u,contents_iff.mpr run⟩

def Checked (p : TypedRABRestored.Program) :=
  ∀ enabled le, Visits (Completed p le) (ForOf.Resize.constructors enabled)

theorem checked_iff : Checked p ↔ TypedRABRestored.Passed p :=
  forall_congr' fun _ => forall_congr' fun _ =>
    ⟨fun h => visits_iff.mpr fun e m => completed_iff.mp (visits_iff.mp h e m),
     fun h => visits_iff.mpr fun e m => completed_iff.mpr (visits_iff.mp h e m)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedRABRestored.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedRABRestored.passBoth bind comment lex read checked mode)

end JsProof.Test262.ResizeRestored
