import Test262RegExpSpaceCall

/-! Stop on the first failed SameValue. Distinguish a failed
observation from an unsupported operation. A failed observation
retains its actual subject, replacement, expected text and heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSpace
open Values (Text)
open StringScripts (World)

inductive Input where
  | literal (s : Text)
  | reference
  deriving Lean.ToExpr

def Input.read : Input → Option Source → Option Text
  | .literal s,_ => some s
  | .reference,some a => some [a.unit]
  | .reference,none => none

structure Row where
  receiver : Input
  inverted : Bool
  template : Text
  expected : Text
  deriving Lean.ToExpr

def Row.query (r : Row) (s : Text) : Query := ⟨s,r.inverted,r.template⟩

structure Program where
  setup : Option Source
  rows : List Row
  deriving Lean.ToExpr

def valid (q : Option Source) :=
  match q with
  | none => true
  | some a => a.ready

def Initialized (q : Option Source) :=
  match q with
  | none => True
  | some a => a.Generated

theorem initialized (ok : valid q = true) : Initialized q := by
  cases q with
  | none => trivial
  | some a => exact generated ok

inductive Answer where
  | pass
  | failed (r : Row) (actual : Text)
  deriving Lean.ToExpr

def execute (q : Option Source) : List Row → World → Option (Answer × World)
  | [],h => some (.pass,h)
  | r::rows,h => do
    let s ← r.receiver.read q
    let (actual,t) ← invoke (r.query s) h
    if actual = r.expected then execute q rows t else return (.failed r actual,t)

def Observed (q : Option Source) (r : Row) (h : World) (actual : Text) (t : World) :=
  ∃ s, r.receiver.read q = some s ∧ Invoked (r.query s) h actual t

inductive Executed (q : Option Source) : List Row → World → Answer → World → Prop where
  | nil : Executed q [] h .pass h
  | cons : Observed q r h r.expected t → Executed q rows t a u →
      Executed q (r::rows) h a u
  | fail : Observed q r h s t → s ≠ r.expected → Executed q (r::rows) h (.failed r s) t

theorem executed (ok : execute q rows h = some (a,t)) : Executed q rows h a t := by
  induction rows generalizing h with
  | nil => cases ok;exact .nil
  | cons r rows ih =>
    rw [execute] at ok
    obtain ⟨s,input,more⟩ := Objects.Assign.bind_some_iff.mp ok
    obtain ⟨⟨actual,u⟩,sent,last⟩ := Objects.Assign.bind_some_iff.mp more
    dsimp only at last
    split at last
    next yes => subst actual;exact .cons ⟨s,input,invoked sent⟩ (ih last)
    next no => cases last;exact .fail ⟨s,input,invoked sent⟩ no

def check (p : Program) := valid p.setup && match execute p.setup p.rows initial with
  | some (.pass,_) => true
  | _ => false

def Verified (p : Program) := Initialized p.setup ∧ ∃ t, Executed p.setup p.rows initial .pass t

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨init,last⟩ := Bool.and_eq_true_iff.mp ok
  split at last
  next t eq => exact ⟨initialized init,t,executed eq⟩
  next => cases last

theorem mismatch (trace : Executed q rows i (.failed r actual) t) :
    actual ≠ r.expected ∧ ∃ h, Observed q r h actual t := by
  generalize ans : Answer.failed r actual = a at trace
  induction trace with
  | nil => cases ans
  | cons _ _ ih => exact ih ans
  | fail observed ne => cases ans;exact ⟨ne,_,observed⟩

theorem counterexample {p : Program}
    (init : valid p.setup = true)
    (bad : execute p.setup p.rows initial = some (.failed r actual,t)) :
    Initialized p.setup ∧ Executed p.setup p.rows initial (.failed r actual) t ∧
      actual ≠ r.expected ∧ ∃ h, Observed p.setup r h actual t := by
  have trace := executed bad
  refine ⟨initialized init,trace,?_⟩
  exact mismatch trace

end JsProof.Test262.RegExpSpace
