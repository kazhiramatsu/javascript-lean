import FlowTypedSpeciesDefaultFile
import Test262TypedSpeciesInherited

/-! Inherited species tests use the direct factory without the factory
argument sweep. Preserve the separate parser and the strictness bit. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.TypedSpeciesInheritedComposition
open TypedSpeciesInherited

def Passed := TypedSpeciesDefaultComposition.WithFactories true

theorem passed_iff {p : TypedSpeciesInherited.Program} :
    Passed p ↔ TypedSpeciesInherited.Passed p := TypedSpeciesDefaultComposition.with_factories_iff

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedSpeciesInherited.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,passed_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,passed_iff.mpr x⟩⟩

theorem passBoth {raw header body : String} {ts : TypedSpeciesInherited.Tokens}
    {p : TypedSpeciesInherited.Program}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (strict : Bool) : Pass strict (script strict raw) :=
  pass_iff.mpr (TypedSpeciesInherited.passBoth bind comment lex parsed ok strict)

end JsProof.Test262.TypedSpeciesInheritedComposition
