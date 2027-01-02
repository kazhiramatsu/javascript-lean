import FlowTypedRABViewsInspect

/-! Attach each typed view query to the shared mutation program and
preserve token groups, source binding and the supplied strict mode. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeViews
open IteratorResize
open Objects.Iteration
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Flow.Linear (machine Code isolate require)
open Flow (Runs)
variable {k : IteratorResize.Kind} {r : Region} {p : IteratorResize.Plan}
  {e : Element} {le : Bool} {s u : IteratorResize.State} {b c : Block}
  {w : Level} {out : Answer} {x y : Row} {z : Final}
open IteratorRegrow (Views rows)
open TypedRABIterator (create table functionId)
open TypedRABViews (Query Expected)
open ResizeIteration (typedCall typed_iff Begins begins_iff Physical physical_iff)
open TypedIntrinsic (Read trace_iff)
variable {m : Buffer} {wrapped : Bool} {xs : List Nat} {vs : Views} {q : Query}
open TypedRABViews (Script grouped read)

def check (k : IteratorResize.Kind) (vs : Views) (_ : Element) (m : Buffer) (q : Query) :
    Code Unit Unit :=
  require (k = q.kind) <| match q.expected with
    | .raised _ => require (m.size < (vs.get q.view).endPos) (.done ())
    | .normal xs => drain m (vs.get q.view) k xs

theorem checked (h : Inspect k vs e le m b q) :
    DataViewFlow.Trace (check k vs e m q) () () () := by
  obtain ⟨image,kind,ok⟩ := h
  rw [check,TypedArrayFactoryComposition.required]
  refine ⟨kind,?_⟩
  cases obs : q.expected <;> rw [obs] at ok
  case raised =>
    dsimp only
    rw [TypedArrayFactoryComposition.required]
    exact ⟨short image ok,Flow.VM.execution_iff.mpr .done⟩
  case normal =>
    dsimp only at ok ⊢
    obtain ⟨_,⟨z,ran,done,seen⟩,_⟩ := ok
    exact drained image (physical_iff.mp ran) done seen

def lens (k : IteratorResize.Kind) (vs : Views) :
    ResizeSequence.Lens (TypedRABViews.engine k vs) :=
  ⟨Inspect k vs,check k vs,inspect_iff,fun _ h => checked h⟩

def Passed (p : Script) :=
  ResizeSequence.Executed (lens p.kind p.body.setup.views) p.body

theorem passed_iff {a : Script} : Passed a ↔ TypedRABViews.Passed a :=
  ResizeSequence.executed_iff

def Pass (strict : Bool) (effective : String) :=
  ∃ pre source items a, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ IteratorFragments.Spells read true items source ∧
    grouped items = some a ∧ Passed a

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedRABViews.Staged.Pass strict effective :=
  ⟨fun ⟨pre,src,items,a,h,c,lex,parse,ok⟩ => ⟨pre,src,items,a,h,c,lex,parse,passed_iff.mp ok⟩,
    fun ⟨pre,src,items,a,h,c,lex,parse,ok⟩ => ⟨pre,src,items,a,h,c,lex,parse,passed_iff.mpr ok⟩⟩

theorem passBoth {src pre source : String} (cert : TypedRABViews.Staged.Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TypedRABViews.Staged.passBoth cert bind comment strict)

end JsProof.Test262.ResizeViews
