import FlowAnnexClosureHistory
import FlowAnnexConflictFile
import Test262AnnexClosureObservation

/-!
Execute the source assertions in order, short-circuiting on a wrong
return value or cell read. The recovered environment and the alias
are parameters of this code. Both are supplied by earlier VM stages.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexClosureComposition
open Objects Flow.Linear
open AnnexEval (State Home V Form Literal)
open AnnexClosure (Closure)
open GeneratorMeta (num key str ascii)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {p : Closure} {r z : State} {f v : V} {strict : Bool} {alias : Object}


open AnnexClosure (Cells globals once settled preserved recovered check)
variable {q : AnnexClosure.Program} {s t : Cells}

def same {S A : Type} (v : V) (expect : Literal) (next : Code S A) :=
  insist (Properties.same v expect.value) next

theorem same_iff {S A : Type} {v : V} {expect : Literal} {next : Code S A}
    {a : A} {s t : S} :
    Trace (same v expect next) s a t ↔ v = expect.value ∧ Trace next s a t := by
  rw [same,← Properties.same_iff]
  cases Properties.same v expect.value with
  | true => exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
  | false =>
    constructor
    · intro h;cases Flow.VM.execution_iff.mp h
    · exact fun h => nomatch h.1

def readBack : Code Cells V := .read fun s => globalValue (globals s) "currentBV"

theorem current_eq (s : Cells) : Trace readBack s s.current s := by
  rw [Trace,trace_iff,readBack,effect,global_eq]
  rfl

def assertions (q : AnnexClosure.Program) (r : State) (alias : Object) (f : V) :
    Code Cells Unit :=
  let p := q.closure
  (call r alias p.home f p.assigned .initialBV).bind fun first =>
    same first q.firstResult <| readBack.bind fun cell =>
      same cell q.finalCell <|
        (call r alias p.home f p.assigned .saved).bind fun last =>
          same last q.aliasResult (.done ())

def checks (q : AnnexClosure.Program) :=
  assertions q (recovered q.closure) (preserved q.closure) q.closure.self

theorem first (p : Closure) : Trace (invoke p .initialBV) (once p) p.output (settled p) :=
  call_iff.mpr (AnnexClosure.call_iff.mp (AnnexClosure.via_snapshot p))

theorem saved (p : Closure) : Trace (invoke p .saved) (settled p) p.output (settled p) :=
  call_iff.mpr (AnnexClosure.call_iff.mp (AnnexClosure.via_saved p (settled p)))

theorem checks_iff :
    Trace (checks q) (once q.closure) () t ↔ check q = true ∧ settled q.closure = t := by
  rw [check,decide_eq_true_eq]
  constructor
  · intro ok
    obtain ⟨_,_,a,left⟩ := bind_iff.mp ok
    obtain ⟨rfl,rfl⟩ := AnnexEvalComposition.unique (first q.closure) a
    obtain ⟨x,y⟩ := same_iff.mp left
    obtain ⟨_,_,b,middle⟩ := bind_iff.mp y
    obtain ⟨rfl,rfl⟩ := AnnexEvalComposition.unique (current_eq _) b
    obtain ⟨v,w⟩ := same_iff.mp middle
    obtain ⟨_,_,c,right⟩ := bind_iff.mp w
    obtain ⟨rfl,rfl⟩ := AnnexEvalComposition.unique (saved q.closure) c
    obtain ⟨endVal,out⟩ := same_iff.mp right
    exact ⟨⟨x,v,endVal⟩,(done_iff.mp out).2⟩
  · rintro ⟨⟨x,y,z⟩,rfl⟩
    refine bind_iff.mpr ⟨_,_,first q.closure,same_iff.mpr ⟨x,?_⟩⟩
    refine bind_iff.mpr ⟨_,_,current_eq _,same_iff.mpr ⟨y,?_⟩⟩
    exact bind_iff.mpr ⟨_,_,saved q.closure,same_iff.mpr ⟨z,.refl⟩⟩

end JsProof.Test262.AnnexClosureComposition
