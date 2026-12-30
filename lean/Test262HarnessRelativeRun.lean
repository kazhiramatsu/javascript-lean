import Test262HarnessRelativeClock

/-!
Every later allocation extends the entire previous Date heap. The catch projection is independent of the message value, so host timezone labels and diagnostic wording do not affect the caught constructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessRelative
open Objects Objects.Dates
open Values (Text Number)
open GeneratorMeta (unpack guarded ascii V)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

structure Program where
  normal : DateRelative.Program
  failures : List Failure
  deriving Repr, Lean.ToExpr

def approved (p : Program) :=
  DateRelative.check p.normal && (!p.failures.isEmpty && p.failures.all Failure.ok)

open DateValueSlot (Ready realm initial)

def Thrown (host : Parser) (w : World Unit) (a : Failure) (t : World Unit) :=
  ∃ i e expected, Realized host a e expected ∧
    DateRealm.Created realm w e i t ∧ DateValueSlot.ValueRead realm 9 t i e ∧
    DateRealm.Resolved realm .offset t i ∧ Adjust e (answer e) ∧
    (answer e).strictEqual expected = false ∧
    ∀ strict message, Error.Caught strict message

theorem thrown (host : Parser) {w : World Unit} (pre : Ready realm 9 w) {a : Failure}
    (ok : a.ok = true) : ∃ t, Thrown host w a t ∧ w.extendsHeap t := by
  obtain ⟨e,expected,made,valid,adjust,ne⟩ := mismatch host ok
  obtain ⟨i,t,obj⟩ := DateRealm.create pre.active valid
  have next := pre.keep obj.extendsOld
  exact ⟨t,⟨i,e,expected,made,obj,DateValueSlot.read next obj.holds,
    DateRealm.resolved next.active obj.holds,adjust,ne,Error.captures⟩,obj.extendsOld⟩

inductive Failures (host : Parser) : World Unit → List Failure → World Unit → Prop where
  | done : Failures host w [] w
  | next (caught : Thrown host w x t) (rest : Failures host t xs u) : Failures host w (x::xs) u

theorem failures (host : Parser) {w : World Unit} (pre : Ready realm 9 w)
    (ok : xs.all Failure.ok = true) : ∃ t, Failures host w xs t ∧ w.extendsHeap t := by
  induction xs generalizing w with
  | nil => exact ⟨_,.done,World.refl _⟩
  | cons x xs ih =>
    rw [List.all_cons] at ok
    obtain ⟨attempt,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨t,step,after⟩ := thrown host pre attempt
    obtain ⟨u,more,later⟩ := ih (pre.keep after) rest
    exact ⟨u,.next step more,World.append after later⟩

def Runs (p : Program) :=
  p.normal.isEmpty = false ∧ p.failures.isEmpty = false ∧
  ∃ t, DateRelative.Sequence realm 9 (initial ()) p.normal t ∧
    ∀ host, ∃ u, Failures host t p.failures u ∧ (initial ()).extendsHeap u

theorem executed {p} (ok : approved p = true) : Runs p := by
  obtain ⟨start,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨present,t,go,after⟩ := DateRelative.verified start
  obtain ⟨nonempty,checks⟩ := Bool.and_eq_true_iff.mp rest
  have seen : p.failures.isEmpty = false := by
    cases empty : p.failures.isEmpty with
    | false => rfl
    | true => rw [empty] at nonempty;cases nonempty
  refine ⟨present,seen,t,go,?_⟩
  intro host
  obtain ⟨u,caught,ext⟩ := failures host ((DateValueSlot.ready ()).keep after) checks
  exact ⟨u,caught,World.append after ext⟩

end JsProof.Test262.HarnessRelative
