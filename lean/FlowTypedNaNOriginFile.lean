import FlowTypedNaNInputs
import FlowTypedNaNRows
import FlowTypedNaNOrigin

/-! Replay both default constructors and the identity-by-origin map
on the mutable helper roster from the parsed program. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.NaNFlow
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
open Values (Datum Number)
open Objects.DataViews (Encoding History Admits replay Bytes)
open Objects.TypedArrays (Witness Element)
open TypedArrayFamily (Factory Features floats)
open TypedNaNCopy (column count nan)
variable {e : Element} {f : Factory} {le half : Bool}
  {log : Objects.DataViews.History} {a b : Witness} {s t : Bytes} {n i : Nat}
open TypedNaNOrigin (Tokens lexAll parse verify)
namespace Origin
variable {p : TypedNaNOrigin.Program}

def Checked (p : TypedNaNOrigin.Program) :=
  Seeded ∧ ∀ flags : Features, flags.immutable = false → ∀ half le,
    Rows (fun e _ => OriginRow p e le) (fun _ e => construct e le) half flags.factories

theorem started (ok : OriginRow p e le) : Trace (construct e le) () () () := by
  obtain ⟨_,_,ready,_⟩ := ok.run
  exact initialized ready

theorem checked_iff : Checked p ↔ TypedNaNOrigin.Passed p := by
  constructor
  · rintro ⟨seed,all⟩
    exact ⟨seeded_iff.mp seed,fun flags no half le =>
      (rows_iff (fun _ _ => originRow_iff) (fun _ _ => started)).mp (all flags no half le)⟩
  · rintro ⟨seed,all⟩
    exact ⟨seeded_iff.mpr seed,fun flags no half le =>
      (rows_iff (fun _ _ => originRow_iff) (fun _ _ => started)).mpr (all flags no half le)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedNaNOrigin.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedNaNOrigin.passBoth bind comment lex read checked mode)


end Origin

end JsProof.Test262.NaNFlow
