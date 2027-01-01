import JPreservationBridgeCountdownPair

/-!
Thread the actual heap and the modern world in lockstep. All calls in a
history use the same parser configuration, including repeated names and
repeated source text.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Countdown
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
open Local (Parsed FreshEval strictRoot inEval)
open Comparison.Mutable (request)
open Property (Table Frame Current root caller readOwn admits admitted)
variable {base start : St} {src : E .t_string} {file : Prog} {out : Out} {p : Program}
  {item : Objects.Value} {n : Nat} {hit : Bool}

variable {w t : World} {obs : Observation}

variable {tests : List Assertion} {events : List Observation} {last : St}

inductive History (cfg : Input) (strict : Bool) :
    St → World → List Assertion → List Observation → World → St → Prop where
  | done {base : St} {w : World} (mirror : Ready strict base w) :
      History cfg strict base w [] [] w base
  | more {base : St} {w next : World} {a : Assertion} {obs : Observation} {p : Program}
      {src : E .t_string} {file : Prog} {post last : St} {out : Out}
      {tests : List Assertion} {events : List Observation} {t : World}
      (pair : Pairing cfg strict base w a obs next p src file post out)
      (rest : History cfg strict post next tests events t last) :
      History cfg strict base w (a :: tests) (obs :: events) t last

theorem history (bridge : Projects (Execution.Derives cfg))
    (start : Ready strict base w)
    (run : Completions.Sequence (driver false) strict w tests events t)
    (ready : ListedInputs strict cfg tests) (full : covered strict tests = true) :
    ∃ last, History cfg strict base w tests events t last := by
  induction run generalizing base with
  | done => exact ⟨_,.done start⟩
  | @more w a obs u tests events t step rest ih =>
    rw [covered,List.all_cons,Bool.and_eq_true] at full
    have active := full.1
    rw [allAgreement] at active
    cases hit : select strict a with
    | none => rw [hit] at active; cases active
    | some p =>
      obtain ⟨_,_,post,_,pair⟩ := step_pair bridge start step hit (ready (.head _) hit)
      obtain ⟨last,tail⟩ := ih pair.after (fun mem ok => ready (.tail _ mem) ok) full.2
      exact ⟨last,.more pair tail⟩


theorem History.last_state (h : History cfg strict base w tests events t last) :
    Ready strict last t ∧ Later base.val last.val := by
  induction h with
  | done init => exact ⟨init,.refl _⟩
  | more pair _ ih => exact ⟨ih.1,pair.later.trans ih.2⟩

theorem History.strict_frame (h : History cfg true base w tests events t last) :
    t.globals = w.globals ∧ last.val.atN 0 = base.val.atN 0 ∧
    (∀ q, Bound (base.val.atN 1) q → getKey (last.val.atN 1) q = getKey (base.val.atN 1) q) := by
  induction h with
  | done => exact ⟨rfl,rfl,fun _ _ => rfl⟩
  | more pair _ ih =>
    have stored := pair.writes
    rw [fresh] at stored
    cases stored with
    | isolated _ _ objects others =>
      exact ⟨ih.1.trans pair.modern.private_globals,ih.2.1.trans objects,
        fun q live => (ih.2.2 q (pair.later.environment q live)).trans (others q live)⟩

theorem History.shared_frame (h : History cfg false base w tests events t last) :
    Mirror last t ∧ last.val.atN 1 = base.val.atN 1 ∧ last.val.atN 2 = base.val.atN 2 := by
  induction h with
  | done init => exact ⟨init,rfl,rfl⟩
  | more pair _ ih =>
    cases pair.writes with
    | shared _ frame => exact ⟨ih.1,ih.2.1.trans frame.env,ih.2.2.trans frame.supply⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Countdown
