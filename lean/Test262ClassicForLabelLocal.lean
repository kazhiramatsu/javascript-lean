import Test262ClassicForLabelNested

/-!
The nearest and explicitly named inner targets agree on the
whole outer state, including the order of writes. This holds for any
threshold and loop size and for both transfer commands.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForLabel
open ClassicFor (Loop Execution Trace Final Tick skip)
open ForOf (Exit Scalar)
open JsProof.Values (Text)
open GeneratorMeta (ascii)

variable {S : Type} {c : Counter S} {s t : S} {e : Exit}

def extraTest (a : Span S) : Span S := ⟨a.tests+1,a.final⟩

theorem proceeds (n v) (ran : c.body s = (e,t)) (go : e.continues c.labels = true) :
    scan c (n+1) v s = extraTest (scan c n (e.carried v) (c.bump t)) := by
  rw [scan,ran]
  simp only [go,↓reduceIte]
  rfl

theorem leaves (n v) (ran : c.body s = (e,t)) (stop : e.continues c.labels = false) :
    scan c (n+1) v s = ⟨1,⟨.body,e.fill (some v),t⟩⟩ := by
  rw [scan,ran]
  simp only [stop,Bool.false_eq_true,↓reduceIte]

def closed (a : Span State) := (a.tests,deliver a)

theorem more {a b : Span State} (ok : closed a = closed b) :
    closed (extraTest a) = closed (extraTest b) :=
  congrArg (fun x => (x.1+1,x.2)) ok

/-- The statement result and write trace agree for the implicit
target and the label on the immediately enclosing loop. The raw break
completions themselves have different targets. -/
theorem same_inner (how cut n v s) :
    closed (scan (inner how cut .nearest) n v s) =
    closed (scan (inner how cut .nested) n v s) := by
  induction n generalizing v s with
  | zero => rfl
  | succ n ih =>
    cases flag : takePair how cut s.i s.j with
    | false =>
      let a := s.append (digit s.i ++ digit s.j)
      have frame (t) : (inner how cut t).body s = (a.1,a.2) := by
        change pairStep how cut t s = _
        rw [pairStep,flag]
        rfl
      rw [proceeds n v (frame .nearest) rfl,proceeds n v (frame .nested) rfl]
      exact more (ih _ _)
    | true =>
      have frame (t) : (inner how cut t).body s = (jump how t,s) := by
        change pairStep how cut t s = _
        rw [pairStep,flag]
        rfl
      cases how with
      | resume =>
        rw [proceeds n v (frame .nearest) rfl,proceeds n v (frame .nested) rfl]
        exact more (ih _ _)
      | stop =>
        rw [leaves n v (frame .nearest) rfl,leaves n v (frame .nested) rfl]
        rfl

theorem same_row (how cut s) : row how cut .nearest s = row how cut .nested s :=
  congrArg Prod.snd (same_inner how cut (s.i+1) .undef {s with j := 0})

theorem same_scan (how cut limit n v s) :
    scan (outer how cut limit (.pairs .nearest)) n v s =
    scan (outer how cut limit (.pairs .nested)) n v s := by
  induction n generalizing v s with
  | zero => rfl
  | succ n ih =>
    have eq : (outer how cut limit (.pairs .nearest)).body s =
        (outer how cut limit (.pairs .nested)).body s := same_row how cut s
    rw [scan,scan,eq]
    dsimp only
    rw [ih]
    rfl

theorem same_local (how cut limit s) :
    perform how cut limit (.pairs .nearest) s = perform how cut limit (.pairs .nested) s :=
  congrArg report (same_scan how cut limit limit .undef {s.reset with i := 0})

end JsProof.Test262.ClassicForLabel
