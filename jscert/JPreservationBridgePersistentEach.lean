import JPreservationBridgePersistentHistory

/-!
Every index observes an actual pair of evaluations and a property still
present after all later evaluations, including ones that reused its name.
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

def Each (cfg : Input) (base : St)
    (tests : List Assertion) (events : List Observation) (last : St) : Prop :=
  ∀ (i : Nat) (a : Assertion), tests[i]? = some a →
    ∃ (before : St) (w : World) (obs : Observation) (t : World) (p : Counter)
      (src : E .t_string) (file : Prog) (post : St) (out : Out),
      events[i]? = some obs ∧ Later base.val before.val ∧
      Pairing cfg before w a obs t p src file post out ∧
      Current last (field p) (.primitive (.flag false))

theorem History.each (h : History cfg base w tests events t last) :
    Each cfg base tests events last := by
  induction h with
  | done =>
    intro i a read
    cases i <;> cases read
  | @more base w next a obs p src file post last out tests events t pair tail ih =>
    intro i row read
    obtain ⟨_,_,work⟩ := pair.legacy.work
    cases i with
    | zero =>
      cases read
      exact ⟨base,w,obs,next,p,src,file,post,out,rfl,.refl _,pair,tail.retains work.written⟩
    | succ i =>
      obtain ⟨s,v,o,u,q,b,f,n,r,observed,later,compared,final⟩ := ih i row read
      exact ⟨s,v,o,u,q,b,f,n,r,observed,work.frame.later.trans later,compared,final⟩

theorem Each.read (h : Each cfg base tests events last)
    (i : Nat) (a : Assertion) (atIndex : tests[i]? = some a) :
    ∃ p, select false a = some p ∧
      Local.Evaluation cfg last caller (Local.identifier p.key) last (flag false) := by
  obtain ⟨_,_,_,_,p,_,_,_,_,_,_,pair,final⟩ := h i a atIndex
  exact ⟨p,pair.selected,final.read (.primitive (.boolean false))⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Persistent
