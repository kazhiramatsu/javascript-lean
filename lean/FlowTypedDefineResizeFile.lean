import FlowTypedDefineResizeRun

/-! Reconstruct every case and the ordered body for both byte orders.
Each fresh test has its own projected heap and backing store. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedDefineResizeComposition
open TypedViewPlan TypedViewComposition TypedDefineResize
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Objects.Assign (indexKey)
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
open TypedResizeComposition (adjust adjust_iff snapshot snapshot_iff)
variable {e : Element} {le : Bool} {b c : Block} {i n : Nat}
  {p : TypedDefineResize.Program} {a : Case}
open TypedArrayFactoryComposition (followed)
open Flow.Linear (isolate isolate_iff)
open Flow (Runs)

def execute (e : Element) (le : Bool) (a : Case) :=
  (beginViews [a.site] e le).bind fun _ =>
    (isolate (first e) (run e le a)).bind fun _ => .done ()

def Checked (p : TypedDefineResize.Program) :=
  ∀ e le, Trace (Flow.Series.compile (execute e le) p) () () () ∧
    ∀ a ∈ p, Tested a e le

theorem checked_iff : Checked p ↔ Verified p := by
  constructor
  · exact fun ok a mem e le => tested_iff.mp ((ok e le).2 a mem)
  · intro all e le
    have each := fun a mem => tested_iff.mpr (all a mem e le)
    refine ⟨TypedArrayVisits.each.mpr ?_,each⟩
    intro a mem
    obtain ⟨⟨_,_,_,_,start,_⟩,b,c,u,_,ran⟩ := each a mem
    rw [execute,followed]
    exact ⟨start,Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr
      ⟨((),u),(),isolate_iff.mpr ⟨Flow.VM.execution_iff.mp ran,rfl⟩,.done⟩)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedDefineResize.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem pass {src header body : String} {ts : Lex.Tokens}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (accepted : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TypedDefineResize.pass joined comment lex parsed accepted strict)

end JsProof.Test262.TypedDefineResizeComposition
