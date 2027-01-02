import JSourceCallOrderJournal

/-!
Derive a journal compositionally by evaluating the expansion and the
continuation of each request in order. Evaluation projects to the
unmodified Runs relation and to actual stack-machine steps.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallOrder
open Flow (Expansion Plan)
open Flow.VM (Config Stack Status step Trace start)
variable {W Q R A B : Type} {d : Expansion W Q R}
  {startAt mid finish last : Config W Q R A} {a b : A}
  {before after log more : List (Q × W)} {point : Q × W} {s u t : W}

inductive Logged {W Q R : Type} (d : Expansion W Q R) :
    {A : Type} → Plan W Q R A → W → A → W → List (Q × W) → Prop where
  | done {A : Type} {a : A} {s : W} : Logged d (.done a) s a s []
  | read {A : Type} {f : W → Plan W Q R A} {a : A} {s t : W} {xs : List (Q × W)} :
      Logged d (f s) s a t xs → Logged d (.read f) s a t xs
  | write {A : Type} {x : Plan W Q R A} {a : A} {s t u : W} {xs : List (Q × W)} :
      Logged d x u a t xs → Logged d (.write u x) s a t xs
  | request {A : Type} {q : Q} {f : R → Plan W Q R A} {r : R} {a : A} {s u t : W}
      {xs ys : List (Q × W)} :
      Logged d (d q) s r u xs → Logged d (f r) u a t ys →
      Logged d (.request q f) s a t ((q,s) :: (xs ++ ys))

variable {p : Plan W Q R A} {k : A → Plan W Q R B} {result : B}

theorem Logged.erase (h : Logged d p s a t log) : Flow.Runs (Flow.plain d) p s a t := by
  induction h with
  | done => exact .done
  | read _ ih => exact .read ih
  | write _ ih => exact .write ih
  | request _ _ first last => exact .request trivial first last

theorem runs_iff :
    Flow.Runs (Flow.plain d) p s a t ↔ ∃ log, Logged d p s a t log := by
  constructor
  · intro run
    induction run with
    | done => exact ⟨_,.done⟩
    | read _ ih => obtain ⟨_,h⟩ := ih; exact ⟨_,.read h⟩
    | write _ ih => obtain ⟨_,h⟩ := ih; exact ⟨_,.write h⟩
    | request _ _ _ first last =>
      obtain ⟨_,first⟩ := first
      obtain ⟨_,last⟩ := last
      exact ⟨_,.request first last⟩
  · exact fun ⟨_,h⟩ => h.erase

theorem Logged.bind (first : Logged d p s a u log) (last : Logged d (k a) u result t more) :
    Logged d (p.bind k) s result t (log ++ more) := by
  induction first with
  | done => exact last
  | read _ ih => exact .read (ih last)
  | write _ ih => exact .write (ih last)
  | request child _ _ ih =>
    rw [List.cons_append,List.append_assoc]
    exact .request child (ih last)

theorem Logged.send {q : Q} {r : R} (body : Logged d (d q) s r t log) :
    Logged d (.send q) s r t ((q,s) :: log) := by
  have h : Logged d (.send q) s r t ((q,s) :: (log ++ [])) := .request body .done
  rw [List.append_nil] at h
  exact h

theorem Logged.path (h : Logged d p s a t log) (k : Flow.VM.Stack W Q R B A) :
    Journal d (.active p s k) log (.active (.done a) t k) := by
  induction h with
  | done => exact .here
  | read _ ih | write _ ih => exact .next rfl (ih k)
  | request _ _ first last =>
    exact .next rfl ((first (.push _ k)).append (.next rfl (last k)))

theorem Logged.unique (h : Logged d p s a t log)
    (other : Journal d (Flow.VM.start p s) more (Flow.VM.start (.done b) u)) :
    log = more ∧ a = b ∧ t = u := by
  have eq := (h.path (.empty : Flow.VM.Stack W Q R A A)).unique other
    (show step d (Flow.VM.start (.done a) t) = .stopped a t by rfl)
    (show step d (Flow.VM.start (.done b) u) = .stopped b u by rfl)
  exact ⟨eq.1,eq.2.2⟩

theorem journal_iff : Journal d (Flow.VM.start p s) log (Flow.VM.start (.done a) t) ↔ Logged d p s a t log := by
  constructor
  · intro path
    obtain ⟨_,h⟩ := runs_iff.mp (Flow.VM.execution_iff.mp path.trace)
    rw [← (h.unique path).1]
    exact h
  · exact fun h => h.path .empty

end JsProof.JSCert.Source.CallOrder

#print axioms JsProof.JSCert.Source.CallOrder.Logged.erase
#print axioms JsProof.JSCert.Source.CallOrder.runs_iff
#print axioms JsProof.JSCert.Source.CallOrder.Logged.bind
#print axioms JsProof.JSCert.Source.CallOrder.Logged.send
#print axioms JsProof.JSCert.Source.CallOrder.Logged.path
#print axioms JsProof.JSCert.Source.CallOrder.Logged.unique
#print axioms JsProof.JSCert.Source.CallOrder.journal_iff
