import JPreservationBridgePersistentPair

/-!
Composition over an arbitrary successful Test262 sequence. The same
caller, world, heap, input table and observations are threaded throughout.
The object table may change. The environment table and allocation cursor
are preserved even when declarations create new properties.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Persistent
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar Assertion Observation World Completion Event returned)
open JsProof.Test262.Completions.Flow (Statement evaluate Listed driver)
open JsProof.Test262.Runtime (Lexeme)
open Cases
open Switch (Exact)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post : St} {cx : Ctx} {strict : Bool} {a : Assertion}

open Total.Heap
open Local (Parsed)
open Comparison.Mutable (Counter request)
open Property (Table Frame Current root caller readOwn admits admitted)
variable {base : St} {src : E .t_string} {file : Prog} {out : Out} {p : Counter}
  {item : Objects.Value} {word : Values.Text}

variable {w t : World} {obs : Observation} {hit : Bool}
variable {tests : List Assertion} {events : List Observation} {last : St}

inductive History (cfg : Input) :
    St → World → List Assertion → List Observation → World → St → Prop where
  | done {base : St} {w : World} (mirror : Mirror base w) :
      History cfg base w [] [] w base
  | more {base : St} {w next : World} {a : Assertion} {obs : Observation} {p : Counter}
      {src : E .t_string} {file : Prog} {post last : St} {out : Out}
      {tests : List Assertion} {events : List Observation} {t : World}
      (pair : Pairing cfg base w a obs next p src file post out)
      (rest : History cfg post next tests events t last) :
      History cfg base w (a :: tests) (obs :: events) t last

theorem history (bridge : Projects (Execution.Derives cfg))
    (start : Mirror base w)
    (run : Completions.Sequence (driver false) false w tests events t)
    (ready : ListedInputs cfg tests) (full : covered false tests = true) :
    ∃ last, History cfg base w tests events t last := by
  induction run generalizing base with
  | done => exact ⟨_,.done start⟩
  | @more w a obs u tests events t step rest ih =>
    rw [covered,List.all_cons,Bool.and_eq_true] at full
    have active := full.1
    rw [allAgreement] at active
    cases hit : select false a with
    | none => rw [hit] at active; cases active
    | some p =>
      obtain ⟨_,_,post,_,pair⟩ := step_pair bridge start step hit (ready (.head _) hit)
      obtain ⟨last,tail⟩ := ih pair.after (fun mem ok => ready (.tail _ mem) ok) full.2
      exact ⟨last,.more pair tail⟩

theorem History.frame (h : History cfg base w tests events t last) :
    Mirror last t ∧ last.val.atN 1 = base.val.atN 1 ∧ last.val.atN 2 = base.val.atN 2 := by
  induction h with
  | done init => exact ⟨init,rfl,rfl⟩
  | more pair _ ih =>
    obtain ⟨_,_,work⟩ := pair.legacy.work
    exact ⟨ih.1,ih.2.1.trans work.frame.env,ih.2.2.trans work.frame.supply⟩

theorem History.retains (h : History cfg base w tests events t last)
    (start : Current base word (.primitive (.flag false))) :
    Current last word (.primitive (.flag false)) := by
  induction h with
  | done => exact start
  | @more base _ _ _ _ p _ _ post _ _ _ _ _ pair _ ih =>
    obtain ⟨_,_,work⟩ := pair.legacy.work
    apply ih
    by_cases same : word = field p
    · rw [same]; exact work.written
    · have ne : Objects.Key.string word ≠ .string (field p) :=
        fun eq => same (Objects.Key.string.inj eq)
      exact ⟨pair.after.table,start.name,(work.frame.others _ ne).trans start.found⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Persistent
