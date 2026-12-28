import Test262EvalResultTransfer
import Test262EvalStrictnessInner
import Test262EvalScopesForms

/-!
ES2025 §§9.1.1.4.14–15 and 19.2.1.3. Side-effect-free preflight over ordinary globals, before installing any declarations. The explicit state contains no Proxy or exotic descriptor reads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalPreflight
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionAccess (Mode)
open GeneratorMeta (World poisonCall fn link hidden)
open EvalResult (Site Engine)

inductive Kind where
  | binding | ordinary | generator
  deriving DecidableEq, Lean.ToExpr

structure Name where
  kind : Kind
  id : String
  deriving DecidableEq, Lean.ToExpr

def canVar (g : Object) (x : String) : Bool :=
  match g.own (key x) with
  | none => g.extensible
  | some _ => true

def canFunction (g : Object) (x : String) : Bool :=
  match g.own (key x) with
  | none => g.extensible
  | some (.data _ w e c) => c || (w && e)
  | some (.accessor _ _ _ c) => c

theorem function_var {g x} (ok : canFunction g x = true) : canVar g x = true := by
  unfold canFunction at ok
  unfold canVar
  cases h : g.own (key x) with
  | some _ => rfl
  | none => rw [h] at ok; exact ok

def allowed (g : Object) (n : Name) :=
  if n.kind = .binding then canVar g n.id else canFunction g n.id

def Definable (g : Object) (ds : List Name) : Prop :=
  (∀ n ∈ ds, n.kind ≠ .binding → canFunction g n.id = true) ∧
  (∀ x, (⟨.binding,x⟩ : Name) ∈ ds →
    (∀ n ∈ ds, n.id = x → n.kind = .binding) → canVar g x = true)

/-- For ordinary globals the order and deduplication of these read-only checks
cannot affect a write. A function with the same name subsumes the var check. -/
theorem definable_iff {g ds} : ds.all (allowed g) = true ↔ Definable g ds := by
  rw [Values.checked_all]
  constructor
  · intro ok
    exact ⟨fun n mem f => (by simpa only [allowed,ite_eq_right f] using ok n mem),
      fun x mem _ => ok ⟨.binding,x⟩ mem⟩
  · rintro ⟨fn,v⟩ n mem
    unfold allowed
    by_cases k : n.kind = .binding
    · rw [ite_eq_left k]
      by_cases found : canVar g n.id = true
      · exact found
      · apply v
        · rw [← k]
          exact mem
        · intro a m same
          by_cases b : a.kind = .binding
          · exact b
          · exact False.elim (found (same ▸ function_var (fn a m b)))
    · exact (ite_eq_right k).trans (fn n mem k)

inductive Destination where
  | privateEval | caller | global
  deriving DecidableEq, Lean.ToExpr

structure Scope where
  globalNames : List String := []
  crossed : ScopeEval.Interval := []
  inFunction : Bool := false
  deriving Lean.ToExpr

def Scope.destination (s : Scope) (direct strict : Bool) : Destination :=
  if strict then .privateEval else if direct && s.inFunction then .caller else .global

/-- Only declarative records separating the call site and variable destination.
Object Environment Records are skipped. No catch parameter intervenes here. -/
def Scope.interval (s : Scope) (direct strict : Bool) : ScopeEval.Interval :=
  match s.destination direct strict with
  | .privateEval => []
  | .caller => s.crossed
  | .global => s.globalNames :: (if direct then s.crossed else [])

def noClash (s : Scope) (direct strict : Bool) (ds : List Name) : Bool :=
  ds.all fun n => !ScopeEval.clashes n.id (s.interval direct strict)

theorem noClash_iff {s direct strict ds} : noClash s direct strict ds = true ↔
    ∀ n ∈ ds, ¬ ScopeEval.Clash n.id (s.interval direct strict) := by
  unfold noClash
  rw [Values.checked_all]
  constructor
  · intro ok n mem clash
    have a := ok n mem
    rw [ScopeEval.clash_iff.mpr clash] at a
    cases a
  · intro ok n mem
    cases h : ScopeEval.clashes n.id (s.interval direct strict) with
    | true => exact False.elim (ok n mem (ScopeEval.clash_iff.mp h))
    | false => rfl

inductive Verdict where
  | ready (whereTo : Destination)
  | syntaxError | typeError
  deriving DecidableEq, Lean.ToExpr

def preflight (s : Scope) (direct strict : Bool) (g : Object) (ds : List Name) :=
  if noClash s direct strict ds then
    if s.destination direct strict = .global then
      if ds.all (allowed g) then Verdict.ready .global else .typeError
    else .ready (s.destination direct strict)
  else .syntaxError

theorem syntax_iff {s direct strict g ds} :
    preflight s direct strict g ds = .syntaxError ↔
      ¬ ∀ n ∈ ds, ¬ ScopeEval.Clash n.id (s.interval direct strict) := by
  rw [← noClash_iff,preflight]
  split
  · rename_i ok
    split
    · split <;> exact ⟨fun h => (nomatch h),fun bad => False.elim (bad ok)⟩
    · exact ⟨fun h => (nomatch h),fun bad => False.elim (bad ok)⟩
  · exact ⟨fun _ => by assumption,fun _ => rfl⟩

theorem type_iff {s direct strict g ds} :
    preflight s direct strict g ds = .typeError ↔
      noClash s direct strict ds = true ∧ s.destination direct strict = .global ∧
        ¬ Definable g ds := by
  rw [← definable_iff,preflight]
  cases noClash s direct strict ds <;> cases s.destination direct strict <;>
    cases ds.all (allowed g) <;> simp

theorem ready_iff {s direct strict g ds dest} :
    preflight s direct strict g ds = .ready dest ↔
      noClash s direct strict ds = true ∧ s.destination direct strict = dest ∧
        (dest = .global → Definable g ds) := by
  rw [← definable_iff,preflight]
  cases noClash s direct strict ds <;> cases s.destination direct strict <;>
    cases ds.all (allowed g) <;> cases dest <;> simp

theorem isolated (s : Scope) (direct : Bool) (g : Object) (ds : List Name) :
    preflight s direct true g ds = .ready .privateEval :=
  ready_iff.mpr ⟨noClash_iff.mpr (fun _ _ h => by cases h),rfl,fun h => nomatch h⟩

end JsProof.Test262.EvalPreflight
