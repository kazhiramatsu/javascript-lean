import FlowCounterProgram

/-!
Join independently certified loop bodies without weakening the retained
invariant. A deterministic plan fixes the post-state, even if the body
relation is initially specified only as a set of allowed transitions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Flow.Counter
open Objects
open TopLevel (Env)
open Objects.CountedLoop (value Increment)
variable {S W A B : Type} {s t u : S} {a : A} {b : B}
  {e f d : Env} {strict : Bool} {k : Key} {i n m limit : Nat}

variable {op : Transition S} {code : Body S} {x : Code S A}

theorem unique {out : A} (ran : Trace x s a t) (other : Trace x s out u) :
    a = out ∧ t = u := by
  rw [trace_iff] at ran other
  induction ran generalizing u with
  | done => cases other; exact ⟨rfl,rfl⟩
  | read _ ih => cases other with | read rest => exact ih rest
  | write _ ih => cases other with | write rest => exact ih rest
  | request => contradiction

theorem Segment.preserves {rel : S → S → Prop}
    (idle : ∀ st, rel st st) (join : ∀ {s t u}, rel s t → rel t u → rel s u)
    (step : ∀ {i s t}, op i s t → rel s t)
    (run : Segment strict k limit op i n e s f t) : rel s t := by
  induction run with
  | nil => exact idle _
  | cons _ body _ _ tail => exact join (step body) tail

theorem Segment.project (supply : ∀ {i s t}, op i s t → Trace (code i) s () t)
    (run : Segment strict k limit op i n e s f t) :
    Trace (fragment strict k limit code i n) (e,s) () (f,t) :=
  fragment_iff.mpr (run.map supply)

theorem Segment.unique (supply : ∀ {i s t}, op i s t → Trace (code i) s () t)
    (one : Segment strict k limit op i n e s f t) (two : Segment strict k limit op i n e s d u) :
    f = d ∧ t = u := by
  have eq := (Counter.unique (one.project (code:=code) (op:=op) supply)
    (two.project (code:=code) (op:=op) supply)).2
  exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩

theorem Closed.unique (supply : ∀ {i s t}, op i s t → Trace (code i) s () t)
    (one : Closed strict k limit op i n e s f t) (two : Closed strict k limit op i m e s d u) :
    n = m ∧ f = d ∧ t = u := by
  induction n generalizing i e s m with
  | zero =>
    obtain ⟨first,last⟩ := one
    cases first
    cases two.1 with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons check =>
      have h := (test_iff.mp check).2.1.symm.trans (test_iff.mp last).2.1
      cases h
  | succ n ih =>
    obtain ⟨first,last⟩ := one
    obtain ⟨second,finish⟩ := two
    cases first with
    | cons pre body post tail =>
      cases second with
      | nil =>
        have h := (test_iff.mp pre).2.1.symm.trans (test_iff.mp finish).2.1
        cases h
      | cons _ other tick rest =>
        cases (Counter.unique post tick).2
        cases (Counter.unique (supply body) (supply other)).2
        rw [Nat.add_succ,← Nat.succ_add] at last finish
        obtain ⟨size,eq⟩ := ih ⟨tail,last⟩ ⟨rest,finish⟩
        exact ⟨congrArg Nat.succ size,eq⟩

theorem closed_congr {other : Transition S} (h : ∀ {i s t}, op i s t ↔ other i s t) :
    Closed strict k limit op i n e s f t ↔ Closed strict k limit other i n e s f t :=
  and_congr (Segment.congr h) Iff.rfl

theorem definition_iff {other : Transition S} (h : ∀ {i s t}, op i s t ↔ other i s t) :
    (∃ n, Closed strict k limit op i n e s f t) ↔
      CountedLoop.Runs strict k limit other i e s f t :=
  (exists_congr fun _ => closed_congr h).trans closed_iff

end JsProof.Flow.Counter
