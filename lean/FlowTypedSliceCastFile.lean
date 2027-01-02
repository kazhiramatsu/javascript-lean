import FlowTypedSliceCastCopy

/-! A full slice with a different element kind. The species call and
the copy use the same pair of views and the same initial byte image. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSliceCastComposition
open TypedSliceCast
open TypedSpecies (sourceBuffer outputBuffer resultId customId original selection)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes)
open TypedArrayFamily (Factory address projection)
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
variable {p : TypedSliceCast.Program} {k alt : Element} {f : Factory} {le : Bool}
  {a b : Witness} {h t : Bytes} {n i : Nat}
open TypedSpeciesDefault (fresh)
open TypedWindowComposition (find find_iff Inherited issue issue_iff)
open TypedSpeciesComposition (Complete complete_iff)
open TypedSetCopy (Pair)

def Run (p : TypedSliceCast.Program) (k alt : Element) (f : Factory) (le : Bool) (h : Bytes) :=
  let n := p.cells.length
  let src := original p k f
  let dst := fresh alt n
  address .constructor k ≠ address .constructor alt ∧ Setup ∧
    (Trace (find (p.sample.request.layout k f).kind .slice) () () () ∧ Inherited (p.sample.request.layout k f) .slice) ∧
    Trace (issue .absent src query) TypedWindow.initial (.normal (allCells n)) TypedWindow.initial ∧
    Construct alt n ∧ Pair src dst n n ∧
    Trace (invoke src alt n) stored (.normal (.copy dst src 0 n)) returned ∧
    Copy src dst le h p.cells

theorem run_iff : Run p k alt f le h ↔ Called p k alt f le h := by
  unfold Run
  dsimp only
  rw [setup_iff,find_iff (l:=p.sample.request.layout k f),issue_iff,construct_iff,invoked,copy_iff]
  exact ⟨fun ⟨u,v,w,x,y,z,s,t⟩ => ⟨u,v,w,x,y,z,s,t⟩,fun ok =>
    ⟨ok.different,ok.edits,ok.method,ok.bounds,ok.built,ok.current,ok.sliced,ok.transferred⟩⟩

def Checked (p : TypedSliceCast.Program) :=
  p.family ≠ .all ∧ Complete p (fun k => Run p k (other p.family k)) false

theorem checked_iff : Checked p ↔ Passed p :=
  and_congr Iff.rfl (complete_iff fun _ _ _ _ _ => run_iff)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedSliceCast.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedSliceCast.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedSliceCastComposition
