import FlowTypedWindowAliasRun

/-! The ordinary-property and value-array profiles have distinct
parsers. Only the shared-write probes restrict the selected factories. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowAliasComposition
open TypedWindowAlias
open TypedWindow (op output post rebase)
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Window (Method Span)
open TypedArrayFamily (Family Factory Features)
open TypedSpecies (Input original resultId sourceBuffer)
open Objects.DataViews (Bytes)
open Flow.Linear (Code effect machine)
open DataViewFlow (Trace)
open GeneratorMeta (V num)
open ByteConversions (Column)
open Values (Datum)
variable {e : Element} {f : Factory} {w : Witness} {cut : Span} {m : Method}
  {a : Input} {q : Probe} {le added : Bool} {mem h t : Bytes} {x y : Datum}
  {xs ys zs : Column} {i : Nat}
open TypedWindowComposition (find)
open TypedTransferPlans (Direct direct_iff)
open TypedCtorNewComposition (expect expect_iff)
variable {area : Area} {p : TypedWindowAlias.Program}

theorem each_iff {A : Type} {ok : A → Prop} {xs : List A} :
    TypedSpan.Every ok xs ↔ ∀ x ∈ xs, ok x :=
  TypedTransferPlans.each True.intro (fun _ _ => Iff.rfl) xs

def Checks (a : Input) (q : Probe) (flags : Features) (half : Bool) :=
  Direct (fun _ e => find e (op q.method)) (fun f e => Conditions a q e f)
    (a.family.elements half) (selected q flags)

theorem checks_iff {flags : Features} {half : Bool} :
    Checks a q flags half ↔ TypedSpan.Every
      (fun f => TypedArrayFamily.Visits (fun e => ∀ le, ∃ mem, Executed a q e f le mem ∧
        Answered a e f le mem q) (a.family.elements half)) (selected q flags) :=
  (direct_iff (ok:=fun f e => ∀ le, ∃ mem, Executed a q e f le mem ∧ Answered a e f le mem q)
    (fun _ _ => conditions_iff)).trans each_iff.symm

def Checked (area : Area) (p : TypedWindowAlias.Program) :=
  Trace (expect (p.probe.area = area)) () () () ∧
  ∀ flags : Features, (p.probe.mutableOnly = false → flags.immutable = false) →
    ∀ half, Checks p.input p.probe flags half

theorem checked_iff : Checked area p ↔ Passed area p := by
  rw [Checked,expect_iff]
  exact ⟨fun ⟨ok,run⟩ => ⟨ok,fun flags valid half => checks_iff.mp (run flags valid half)⟩,
    fun hit => ⟨hit.profile,fun flags valid half => checks_iff.mpr (hit.visited flags valid half)⟩⟩

def Pass (area : Area) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse area ts = some p ∧ Checked area p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass area strict effective ↔ TypedWindowAlias.Pass area strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse area ts = some p)
    (checked : verify area p = true) (mode : Bool) : Pass area mode (script mode src) :=
  pass_iff.mpr (TypedWindowAlias.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedWindowAliasComposition
