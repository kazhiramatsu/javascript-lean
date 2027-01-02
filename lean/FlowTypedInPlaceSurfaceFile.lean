import FlowTypedInPlaceSurfaceBatch

/-! Preserve the symbol freshness constraint and the exact result
assertions for the ordinary-property and primitive-sort scripts. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInPlaceSurfaceComposition
open TypedInPlaceSurface
open TypedArrayFamily (Family Factory Features)
open Objects (Calls Heap Key)
open Objects.TypedArrays (Element Witness)
open Values (Datum)
open ByteConversions (Column)
open Flow.Linear (Code)
open DataViewFlow (Trace)
variable {family : Family} {e : Element} {f : Factory} {le : Bool} {i j n : Nat}
  {s t : Objects.DataViews.History} {w : Witness} {v : Fields} {x : Datum} {xs ys : Column}
variable {area : TypedInPlaceSurface.Area} {p : TypedInPlaceSurface.Program}
  {b : TypedInPlaceSurface.Body}

inductive Executed (family : Family) : TypedInPlaceSurface.Area → TypedInPlaceSurface.Body → Prop where
  | ordinary {d : Values.Text} {n : Nat} {v : Fields} :
      (∀ prior : Symbols.Pool, Symbols.Earlier prior →
        Issued prior d ∧ Across family (fields n v (Symbols.next prior))
          (After n v (Symbols.next prior))) →
      Executed family .props (.props d n v v)
  | primitive {xs ys : Column} : Altered family →
      Across family (prepare xs) (Sorted family xs ys) →
      Executed family .primitive (.primitive xs ys false)

theorem executed_iff : Executed family area b ↔ Finished family area b := by
  constructor
  · intro h
    cases h with
    | ordinary all =>
      refine .ordinary fun prior valid => ?_
      obtain ⟨issued,run⟩ := all prior valid
      exact ⟨issued,(across_iff (fun _ _ _ => fields_iff)).mp run⟩
    | primitive setup run =>
      exact .primitive (altered_iff.mp setup) ((across_iff (fun _ _ _ => prepare_iff)).mp run)
  · intro h
    cases h with
    | ordinary all =>
      refine .ordinary fun prior valid => ?_
      obtain ⟨issued,run⟩ := all prior valid
      exact ⟨issued,(across_iff (fun _ _ _ => fields_iff)).mpr run⟩
    | primitive setup run =>
      exact .primitive (altered_iff.mpr setup) ((across_iff (fun _ _ _ => prepare_iff)).mpr run)

def Checked (area : TypedInPlaceSurface.Area) (p : TypedInPlaceSurface.Program) :=
  Executed p.family area p.body

theorem checked_iff : Checked area p ↔ Passed area p := executed_iff

def Pass (area : TypedInPlaceSurface.Area) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse area ts = some p ∧ Checked area p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass area strict effective ↔ TypedInPlaceSurface.Pass area strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse area ts = some p)
    (checked : verify area p = true) (mode : Bool) : Pass area mode (script mode src) :=
  pass_iff.mpr (TypedInPlaceSurface.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedInPlaceSurfaceComposition
