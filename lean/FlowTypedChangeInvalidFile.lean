import FlowTypedChangeInvalidDetach

/-! The borrowed-only script has no detach helper. The other scripts
add that second experiment on every applicable buffer factory. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChangeInvalidComposition
open TypedChangeInvalid
open TypedArrayFamily (Family Factory Features)
open Objects (Object Key Calls Heap)
open Objects.TypedArrays (Element)
open GeneratorMeta (V)
open Flow.Linear (Code machine require require_iff isolate isolate_iff)
open DataViewFlow (Trace)
open TypedArrayBrandComposition (send send_iff)
open TypedSetStoreComposition (assertResult assert_iff)
variable {e : Element} {f : Factory} {p : TypedChangeInvalid.Program} {m : Method}
  {o u : Object} {k : Key} {rows : Table} {v : V} {d : Bool}

def Verified (d : Bool) (p : TypedChangeInvalid.Program) :=
  p.op.follows = d ∧ p.rows ≠ [] ∧ Borrowed p.op p.rows ∧ (d = true → Extra p)

theorem verified_iff : Verified d p ↔ Passed d p := by
  rw [Verified,loop_iff]
  exact ⟨fun ⟨a,b,c,g⟩ => ⟨a,b,c,fun h => extra_iff.mp (g h)⟩,
    fun ok => ⟨ok.body,ok.nonempty,ok.tested,fun h => extra_iff.mpr (ok.extra h)⟩⟩

def Pass (withDetach strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified withDetach p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass d strict effective ↔ TypedChangeInvalid.Pass d strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,verified_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,verified_iff.mpr x⟩⟩

theorem passBoth {withDetach : Bool} {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify withDetach p = true) (mode : Bool) : Pass withDetach mode (script mode src) :=
  pass_iff.mpr (TypedChangeInvalid.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedChangeInvalidComposition
