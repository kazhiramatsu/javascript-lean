import FlowClassicForCountPattern
import Test262ClassicForCount

/-!
Both parsed forms use VM histories rooted at the source's initial cells.
The projection also recovers exact arithmetic and the formula for the sum.
The lexical pattern reports the assignment after restoring the outer scope.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForCountComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForComposition (Actions Execution execution_iff finishAt finish_iff Simulation)
open ForOf (Exit Fault Scalar)
open ForOf.Lexical (Answer num)
open ClassicForCells (Cell)
open ClassicForCount (current result total)
variable {x z n k limit : Nat} {fixed : Bool} {labels : List String}


open ClassicForCount (lex parse check)
variable {strict : Bool} {src : String}

open ClassicForCount (outer singleEnd)
variable {p : ClassicForCount.Program} {expected : Nat}

def sum (x limit n : Nat) : Code World (ClassicForComposition.Answer × Nat) :=
  (finishAt (machine x limit) [] (n+1)).bind fun out =>
    .read fun s => .done (out,s.sum)

def Summed (fixed : Bool) (x z n expected : Nat) :=
  x ≤ 1000 ∧ z+n ≤ 1000 ∧
  Trace (sum x (z+n) n) (ClassicForCount.start fixed x z)
    (((result fixed x z n).phase,(result fixed x z n).exit),expected) (result fixed x z n).state

theorem summed_iff : Summed fixed x z n expected ↔
    ClassicForCount.Summed fixed x z n expected := by
  have runs := (launched (s := ClassicForCount.start fixed x z) (x := x) rfl).mpr
    (ClassicForCount.execution fixed x z n)
  rw [Summed,Trace,trace_iff,sum,sequence,trace_iff.mp (finish_iff.mpr runs)]
  dsimp only [Bind.bind,Option.bind,effect]
  rw [Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq,and_iff_right rfl,and_iff_left rfl]
  constructor
  · rintro ⟨operand,limit,answer⟩
    refine ⟨operand,limit, (launched rfl).mp runs,ClassicForCount.precise operand limit,
      ClassicForCount.read_at _ _,answer,?_,rfl⟩
    rw [← answer]
    exact ClassicForCount.sum_formula _ _ _
  · exact fun h => ⟨h.operand,h.limit,h.answer⟩

def Observed : ClassicForCount.Program → Prop
  | .count fixed x z n expected => Summed fixed x z n expected
  | .pattern v wants => v ≤ 1000 ∧ Trace (patternRun v) (outer 0)
      ((1,0),.normal (some (.num v)),wants) (singleEnd v).state

theorem observed_iff : Observed p ↔ ClassicForCount.Observed p := by
  cases p with
  | count fixed x z n expected =>
    rw [Observed,summed_iff]
    constructor
    · exact ClassicForCount.Observed.count
    · intro ok; cases ok with | count h => exact h
  | pattern v wants =>
    rw [Observed,pattern_iff]
    constructor
    · rintro ⟨small,hit⟩
      exact .pattern small (Values.Number.natural_exact (Nat.le_trans small (by decide)))
        (ClassicForCount.bound_one v) hit
    · intro ok;cases ok with | pattern small _ _ eq => exact ⟨small,eq⟩

theorem check_iff : check p = true ↔ Observed p := ClassicForCount.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff : Pass strict src ↔ ClassicForCount.Pass strict src :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl observed_iff)

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay (h : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  ClassicForCount.replay (pass_iff.mp h)

end JsProof.Test262.ClassicForCountComposition
