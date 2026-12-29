import Test262GeneratorGoalSyntax

/-!
ECMA-262 (2025) §§13.3.1.1, 15.5.1, 15.6.1 and 20.2.1.1.1.
The syntactic goals for the two fragments are never Module. By
contrast the YieldExpression restriction for formal parameters
belongs to the assembled generator expression. Parsing a yield in
a body neither executes it nor triggers this early error.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorGoal
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
inductive Site where
  | parameters | body | combined
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Goal where
  | moduleGoal
  | fragment (family : Family) (site : Site)
  deriving Repr, DecidableEq

def ForbidsMeta (g : Goal) : Prop := g ≠ .moduleGoal

inductive Rejected (k : Family) (s : Source) : Site → Prop where
  | parameter : ForbidsMeta (.fragment k .parameters) →
    s.formals.atom = .importMeta → Rejected k s .parameters
  | body : ForbidsMeta (.fragment k .body) →
    s.formals.atom ≠ .importMeta → s.body.atom = .importMeta → Rejected k s .body
  | yieldInFormals :
    s.formals.atom ≠ .importMeta → s.body.atom ≠ .importMeta →
    k.star = true → s.formals.atom = .suspend → Rejected k s .combined

def failure (k : Family) (s : Source) : Option Site :=
  if s.formals.atom = .importMeta then some .parameters
  else if s.body.atom = .importMeta then some .body
  else if k.star = true ∧ s.formals.atom = .suspend then some .combined
  else none

theorem failure_iff {k s i} : failure k s = some i ↔ Rejected k s i := by
  unfold failure
  constructor
  · intro h
    split at h
    · cases h
      exact .parameter (fun e => nomatch e) (by assumption)
    next no =>
      split at h
      · cases h
        exact .body (fun e => nomatch e) no (by assumption)
      next ready =>
        split at h
        next trigger =>
          cases h
          exact .yieldInFormals no ready trigger.1 trigger.2
        next => cases h
  · intro h
    cases h with
    | parameter _ f => rw [ite_eq_left f]
    | body _ a b => rw [ite_eq_right a,ite_eq_left b]
    | yieldInFormals a b c d => rw [ite_eq_right a,ite_eq_right b,ite_eq_left (And.intro c d)]

theorem Rejected.unique {k s i j} (p : Rejected k s i) (q : Rejected k s j) : i = j :=
  Option.some.inj ((failure_iff.mpr p).symm.trans (failure_iff.mpr q))

inductive Status where
  | denied
  | permitted (source : Source) (error : Option Site)

def compile (allowed : Bool) (k : Family) (args : List Text) : Option Status := do
  if !allowed then return .denied
  let s ← Inner.parse k args
  return .permitted s (failure k s)

def SyntaxError (k : Family) (args : List Text) (i : Site) : Prop :=
  ∃ s, Inner.Parsed k args s ∧ Rejected k s i

theorem syntax_iff {k args i} :
    (∃ s, compile true k args = some (.permitted s (some i))) ↔ SyntaxError k args i := by
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨_,parsed,ok⟩ := unpack
      (show (Inner.parse k args >>= fun t => some (Status.permitted t (failure k t))) =
        some (.permitted s (some i)) from h)
    simp only [Option.some.injEq,Status.permitted.injEq] at ok
    exact ⟨_,Inner.parse_iff.mp parsed,failure_iff.mp ok.2⟩
  · rintro ⟨s,a,b⟩
    exact ⟨_,repack (Inner.parse_iff.mpr a)
      (show some (Status.permitted s (failure k s)) = some (.permitted s (some i))
        by rw [failure_iff.mpr b])⟩

theorem denied (k : Family) (args : List Text) : compile false k args = some .denied := rfl

end JsProof.Test262.GeneratorGoal
