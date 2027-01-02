import FlowTypedReverseSeries

/-! Two source areas. Both thread the same backing through every
constructor, including the optional Float16 case when present. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedReverseComposition
open TypedReverse
open TypedArrayFamily (Family Factory Features)
open Objects.TypedArrays (Element Witness)
open Values (Datum)
open TypedArrayStates (bufferId targetId secondId)
open TypedArrayBrands (number)
open ByteConversions (Column atIndex)
open TypedSwapComposition (Reversed reversed_iff)
open Flow.Linear (Code)
open DataViewFlow (Trace)
variable {e : Element} {w : Witness} {le : Bool} {i id n m : Nat}
  {s t : Objects.DataViews.History} {len : Option Nat} {xs : Column}
  {q : TypedReverse.Plan} {p : Turn} {long : Bool} {es : List Element}
variable {area : TypedReverse.Area} {pr : TypedReverse.Program}
  {family : Family} {b : TypedReverse.Body}

inductive Executed (family : Family) : TypedReverse.Area → TypedReverse.Body → Prop where
  | identity : (∀ half le, ∃ t, Reusing le (family.elements half) [] t ∧ TypedSwaps.Blank t) →
      Executed family .identity (.identity 0)
  | views {q : TypedReverse.Plan} : (∀ half le, ∃ t,
      Sequence (fun e => Coupling q e le) (family.elements half) [] t ∧ Valid t) →
      Executed family .views (.views q)

theorem executed_iff : Executed family area b ↔ Ran family area b := by
  constructor
  · intro act
    cases act with
    | identity all =>
      apply Ran.identity
      intro half le
      obtain ⟨last,run,blank⟩ := all half le
      exact ⟨last,reusing_iff.mp run,blank⟩
    | views all =>
      apply Ran.views
      intro half le
      obtain ⟨last,run,valid⟩ := all half le
      exact ⟨last,chain_iff.mp run,valid⟩
  · intro old
    cases old with
    | identity all =>
      apply Executed.identity
      intro half le
      obtain ⟨last,run,blank⟩ := all half le
      exact ⟨last,reusing_iff.mpr run,blank⟩
    | views all =>
      apply Executed.views
      intro half le
      obtain ⟨last,run,valid⟩ := all half le
      exact ⟨last,chain_iff.mpr run,valid⟩

def Checked (area : TypedReverse.Area) (p : TypedReverse.Program) :=
  p.bytes = capacity ∧ (∀ flags : Features, flags.direct = [.passthrough]) ∧
    Executed p.family area p.body

theorem checked_iff : Checked area pr ↔ Passed area pr :=
  ⟨fun ⟨size,order,run⟩ => ⟨size,order,executed_iff.mp run⟩,
    fun old => ⟨old.capacity64,old.order,executed_iff.mpr old.executed⟩⟩

def Pass (area : TypedReverse.Area) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse area ts = some p ∧ Checked area p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass area strict effective ↔ TypedReverse.Pass area strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {p : TypedReverse.Program} {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse area ts = some p)
    (checked : verify area p = true) (mode : Bool) : Pass area mode (script mode src) :=
  pass_iff.mpr (TypedReverse.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedReverseComposition
