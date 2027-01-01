import FlowTypedCallbackCountBody

/-! Fresh initializations make the data-shadow and throwing-getter
trials independent. Both preserve the same factory and element choice. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedCallbackCountComposition
open TypedCallbackCount
open Objects.TypedArrays (Element)
open Objects.TypedArrays.Callback.Count (Counter Job)
open TypedArrayFamily (Family Factory Features Visits visits_iff)
open TypedArrayIndex (Prepared)
open Flow.Callback.Typed (Trace trace_iff)
variable {fam : Family} {k : Element} {f : Factory} {le : Bool} {t : Trial}
  {mem : Objects.DataViews.Bytes}

def Passed (p : TypedCallbackCount.Program) : Prop :=
  ∀ flags : Features, flags.immutable = false → ∀ half little, ∀ f ∈ flags.factories,
    Visits (fun k => Completed p.family p.first k f little ∧ Completed p.family p.second k f little)
      (p.family.elements half)

theorem passed_iff {p : TypedCallbackCount.Program} : Passed p ↔ TypedCallbackCount.Passed p := by
  constructor
  · intro ran flags off half le f selected
    apply visits_iff.mpr
    intro k member
    obtain ⟨first,second⟩ := visits_iff.mp (ran flags off half le f selected) k member
    exact ⟨done_iff.mp first,done_iff.mp second⟩
  · intro ran flags off half le f selected
    apply visits_iff.mpr
    intro k member
    obtain ⟨first,second⟩ := visits_iff.mp (ran flags off half le f selected) k member
    exact ⟨done_iff.mpr first,done_iff.mpr second⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedCallbackCount.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,passed_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,passed_iff.mpr x⟩⟩

theorem passBoth {raw header body : String} {ts : TypedCallbackCount.Tokens}
    {p : TypedCallbackCount.Program}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (strict : Bool) : Pass strict (script strict raw) :=
  pass_iff.mpr (TypedCallbackCount.passBoth bind comment lex parsed ok strict)

end JsProof.Test262.TypedCallbackCountComposition
