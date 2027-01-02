import FlowClassicForInEvalSequence
import Test262ClassicForInEval

/-!
Compile the source array before the list of membership checks. Both
mode-specific traces are part of the certificate, as are the decoded
inner Scripts and the visible effect of a sloppy var declaration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForInEvalComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForComposition (Actions Models Execution execution_iff finishAt finish_iff)
open ClassicForInEval (Query Outcome entries contains number index)
open ForOf (Exit Scalar Fault)
open Objects.Assign (indexKey)
variable {h : Objects.Heap Unit} {v u : Scalar} {strict : Bool} {q : Query}
  {r : ClassicForInEval.Outcome} {qs : List Query}


open ClassicForInEval (lex parse check Source result writes)
variable {p : ClassicForInEval.Program} {src : String}

def run (strict : Bool) (p : ClassicForInEval.Program) :=
  (allocate p.elements).bind fun heap => visits heap strict p.queries

def Observed (strict : Bool) (p : ClassicForInEval.Program) :=
  Trace (run strict p) (.num p.value) () (result strict (.num p.value) p.queries)

theorem observed_iff : Observed strict p ↔ ClassicForInEval.Observed strict p := by
  rw [Observed,run,bind_iff]
  apply exists_congr
  intro heap
  have allocate_iff (v u : Scalar) : Trace (allocate p.elements) v heap u ↔
      ClassicForInEval.create p.elements = some heap ∧ v = u := by
    rw [Trace,trace_iff,allocate_eq]
    cases ClassicForInEval.create p.elements with
    | none => exact ⟨(fun h => nomatch h),fun h => nomatch h.1⟩
    | some =>
      dsimp only [Option.map]
      rw [Option.some.injEq,Prod.mk.injEq,Option.some.injEq]
  constructor
  · rintro ⟨u,start,tail⟩
    obtain ⟨ok,rfl⟩ := (allocate_iff ..).mp start
    exact ⟨ok,visits_iff.mp tail⟩
  · rintro ⟨ok,tail⟩
    exact ⟨_,(allocate_iff ..).mpr ⟨ok,rfl⟩,visits_iff.mpr tail⟩

theorem check_iff : check p = true ↔ ∀ strict, Observed strict p :=
  ClassicForInEval.check_iff.trans (forall_congr' fun _ => observed_iff.symm)

theorem visible (ok : Observed false p) (has : writes p.queries = true) :
    Trace (run false p) (.num p.value) () (.bool true) := by
  rw [Observed,ClassicForInEval.sloppy_result,has] at ok
  exact ok

def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Source ts p ∧
    Observed strict p ∧ ∀ mode, Observed mode p

theorem pass_iff : Pass strict src ↔ ClassicForInEval.Pass strict src :=
  exists_congr fun _ => exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Iff.rfl (and_congr observed_iff (forall_congr' fun _ => observed_iff))))

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,ClassicForInEval.complete parsed,
    check_iff.mp ok strict,check_iff.mp ok⟩

theorem replay (h : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  ClassicForInEval.replay (pass_iff.mp h)

end JsProof.Test262.ClassicForInEvalComposition
