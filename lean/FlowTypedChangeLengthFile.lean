import FlowTypedChangeLengthSerial

/-! Exercise both shadow values on each factory, then check the
separate series on the shared prototype. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChangeLengthComposition
open TypedChangeLength
open TypedArrayFamily (Family Factory Features)
open Objects.TypedArrays (Element)
open GeneratorMeta (num)
open Flow.Linear (Code)
variable {e : Element} {f : Factory} {le : Bool}
  {n k : Nat} {r : TypedChange.Row} {op : TypedChange.Action}
open TypedCtorNewComposition (acquire)
open TypedAnswerComposition (each_iff)
open TypedArrayFactoryComposition (followed)
open TypedTransferPlans (Direct direct_iff)
variable {p : TypedChangeLength.Program}

def pair (r : TypedChange.Row) (_ : Factory) (e : Element) :=
  (acquire e r.origin.source).bind fun _ => acquire e r.origin.source

def Both (r : TypedChange.Row) (le : Bool) (f : Factory) (e : Element) :=
  Details r le 2 f e ∧ Details r le 5 f e

theorem pair_iff : (DataViewFlow.Trace (pair r f e) () () () ∧ Both r le f e) ↔
    First r e f le 2 ∧ First r e f le 5 := by
  rw [pair,followed,Both,← trial_iff,← trial_iff]
  exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a,c⟩,b,d⟩,fun ⟨⟨a,c⟩,b,d⟩ => ⟨⟨a,b⟩,c,d⟩⟩

def Checked (p : TypedChangeLength.Program) :=
  TypedCallbackLength.parent = shared 0 ∧
  ∀ flags : Features, flags.immutable = false → ∀ half le,
    Direct (pair p.row) (Both p.row le) (Family.numeric.elements half) flags.factories ∧
    Serial p.row le 0 (Family.numeric.elements half)

theorem checked_iff : Checked p ↔ Passed p := by
  constructor
  · rintro ⟨original,all⟩
    refine ⟨original,?_⟩
    intro flags valid half le
    rw [each_iff,← serial_iff]
    obtain ⟨first,last⟩ := all flags valid half le
    exact ⟨(direct_iff (fun f _ => pair_iff (f:=f))).mp first,last⟩
  · intro old
    refine ⟨old.original,?_⟩
    intro flags valid half le
    obtain ⟨first,last⟩ := old.visits flags valid half le
    exact ⟨(direct_iff (ok:=fun f e => First p.row e f le 2 ∧ First p.row e f le 5)
      (fun f _ => pair_iff (f:=f))).mpr (each_iff.mp first),serial_iff.mpr last⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedChangeLength.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedChangeLength.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedChangeLengthComposition
