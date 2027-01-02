import FlowTypedLocaleFormatLiteral
import Test262TypedLocaleTag

/-! A normal two-element run agrees with an independent separator
measurement and an explicit ordinary join. Both check a full visit
count. No specific punctuation is required of the host. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedLocaleTagComposition
open TypedLocaleTag
open TypedLocale (Memory Hook initial)
open TypedSpecies (Input)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrayFamily (Factory Features)
open Flow.Linear (Code machine effect)
open DataViewFlow (Trace)
open GeneratorMeta (V str)
open Values (Text)
variable {p : TypedLocaleTag.Program} {a : Input} {e : Element} {f : Factory} {le : Bool}
  {mem : Bytes} {s : Snapshot} {h t : Memory} {x : Hook}
open TypedLocaleFormat.Literal (tag1 tag2)
open TypedLocaleFormatComposition (Read read_iff Tags tags_iff)
open TypedLocaleComposition (run run_iff Sheet sheet_iff)
open TypedCtorNewComposition (expect expect_iff)
open Objects.ArrayJoin (render)

def Output (p : TypedLocaleTag.Program) (s : Snapshot) (t : Memory) :=
  Trace (expect (Recorded p t)) () () () ∧ p.expected = [tag1,tag2] ∧ p.count = 2 ∧
    ∀ sep, Text.Representable sep → (render sep 0 [] p.expected).length ≤ 9007199254740991 →
    Read sep ∧ Tags sep ∧ ∀ args, Trace (run p.hook s sep args) (initial p.hook)
      (.normal (render sep 0 [] p.expected),p.count) t

theorem output_iff : Output p s t ↔ Return p s t := by
  constructor
  · rintro ⟨seen,labels,total,all⟩
    refine ⟨expect_iff.mp seen,labels,total,fun sep valid fits => ?_⟩
    obtain ⟨a,b,c⟩ := all sep valid fits
    exact ⟨read_iff.mp a,tags_iff.mp b,fun args => run_iff.mp (c args)⟩
  · intro ok
    refine ⟨expect_iff.mpr ok.record,ok.expected,ok.calls,fun sep valid fits => ?_⟩
    obtain ⟨a,b,c⟩ := ok.result sep valid fits
    exact ⟨read_iff.mpr a,tags_iff.mpr b,fun args => run_iff.mpr (c args)⟩

def Checked (p : TypedLocaleTag.Program) :=
  Sheet p.input fun _ _ _ s => ∃ t, Output p s t

theorem checked_iff : Checked p ↔ Passed p := by
  apply sheet_iff
  intro e f
  constructor
  · rintro ⟨get,all⟩
    refine ⟨get,fun le => ?_⟩
    obtain ⟨mem,ready,t,returned⟩ := all le
    exact ⟨mem,t,ready,output_iff.mp returned⟩
  · intro ok
    refine ⟨ok.method,fun le => ?_⟩
    obtain ⟨mem,t,ready,returned⟩ := ok.run le
    exact ⟨mem,ready,t,output_iff.mpr returned⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedLocaleTag.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedLocaleTag.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedLocaleTagComposition
