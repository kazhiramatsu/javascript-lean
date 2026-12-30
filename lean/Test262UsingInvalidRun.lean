import Test262UsingInvalidAssertion

/-!
A Script var is backed by the global object. The corresponding function-scoped var in asyncTest is private to the active function. Only a single Symbol() is permitted, immediately before the final assertion that consumes it. The two well-known symbols already occupy slots zero and one.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingInvalid
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (initial gate load load_iff Reads)
open ResourceQueue (promise settle subscribe run)

structure Program where
  async : Bool
  attempts : List Input
  deriving Repr, Lean.ToExpr

def Program.symbol (p : Program) := p.attempts.any Input.freshSymbol

def begin (p : Program) : Option World :=
  let h := initial (kind p.async)
  if p.async then some (ResourcePromise.fresh 11 h).2
  else if p.symbol then GlobalVar.introduce 2 h (key "s") else some h

def bind (a : Bool) (h : World) : Option World := do
  guard (load (kind a) h 2 "Symbol" = some (.object 19))
  guard (ResourceStack.callable h 19)
  if a then return h
  let t ← GlobalVar.place 2 h (key "s") (.symbol 2)
  guard (load .sync t 2 "s" = some (.symbol 2))
  return t

def BoundSymbol (a : Bool) (h t : World) :=
  Reads (kind a) h 2 "Symbol" (.object 19) ∧ ResourceStack.callable h 19 = true ∧
    (if a then t = h else Reads .sync t 2 "s" (.symbol 2) ∧
      ∀ strict, GlobalVar.Placed 2 (ResourceStack.calls .sync) strict h (key "s") (.symbol 2) t)

theorem bound {a h t} (ok : bind a h = some t) : BoundSymbol a h t := by
  obtain ⟨_,symbol,rest⟩ := unpack ok
  obtain ⟨_,fn,last⟩ := unpack rest
  refine ⟨load_iff.mp (gate.mp symbol),guarded fn,?_⟩
  cases a
  · obtain ⟨u,put,checks⟩ := unpack last
    obtain ⟨_,read,endOK⟩ := unpack checks
    cases endOK
    exact ⟨load_iff.mp (gate.mp read),fun strict => GlobalVar.placed _ put strict⟩
  · exact (Option.some.inj last).symm

def sequence (a : Bool) : List Input → World → Option World
  | [],h => some h
  | x::xs,h => do
    if x.freshSymbol then
      guard xs.isEmpty
      attempt a x (← bind a h)
    else sequence a xs (← attempt a x h)

inductive Ran (a : Bool) : List Input → World → World → Prop where
  | nil : Ran a [] h h
  | next : x.freshSymbol = false → Checked a x h v → Ran a xs v t → Ran a (x::xs) h t
  | symbol : x.freshSymbol = true → BoundSymbol a h v → Checked a x v t → Ran a [x] h t

theorem executed {a xs h t} (ok : sequence a xs h = some t) : Ran a xs h t := by
  induction xs generalizing h with
  | nil => cases ok;exact .nil
  | cons x xs ih =>
    rw [sequence] at ok
    cases use : x.freshSymbol with
    | false =>
      rw [use] at ok
      obtain ⟨_,actual,rest⟩ := unpack ok
      exact .next use (checked actual) (ih rest)
    | true =>
      rw [use] at ok
      obtain ⟨_,empty,rest⟩ := unpack ok
      obtain ⟨_,put,actual⟩ := unpack rest
      cases List.isEmpty_iff.mp (guarded empty)
      exact .symbol use (bound put) (checked actual)

def complete (h : World) : Option ResourceQueue.State := do
  let s ← subscribe {world:=h} 0 .observe
  let t ← settle s 0
  run 1 t

def finish (a : Bool) (h : World) : Bool :=
  if a then (complete h).any fun s =>
    decide (s.executed = [.observe]) && decide (s.finished = some ResourcePromise.success) &&
      s.jobs.queue.isEmpty && s.jobs.unhandled.isEmpty
  else true

def Finished (a : Bool) (h : World) : Prop :=
  if a then ∃ s, complete h = some s ∧ s.executed = [.observe] ∧
    s.finished = some ResourcePromise.success ∧ s.jobs.queue = [] ∧ s.jobs.unhandled = []
  else True

theorem finished {a h} (ok : finish a h = true) : Finished a h := by
  cases a
  · exact True.intro
  · cases b : complete h with
    | none => rw [finish,b] at ok; cases ok
    | some s =>
      rw [finish,b,ite_eq_left rfl] at ok
      dsimp only [Option.any] at ok
      rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
        decide_eq_true_eq] at ok
      exact ⟨_,b,ok.1.1.1,ok.1.1.2,List.isEmpty_iff.mp ok.1.2,List.isEmpty_iff.mp ok.2⟩

def verify (helpers : Bool) (p : Program) : Bool :=
  decide (p.async = helpers) && !p.attempts.isEmpty &&
    ((begin p).bind (sequence p.async p.attempts)).any (finish p.async)

structure Passed (helpers : Bool) (p : Program) : Prop where
  helper : p.async = helpers
  nonempty : p.attempts ≠ []
  symbols : ∀ k, ResourceStack.marker k ≠ 2
  calls : ∃ h t, begin p = some h ∧
    (p.async = false → p.symbol = true → ∀ strict,
      GlobalVar.Introduced 2 strict (initial .sync) (key "s") h) ∧
    Ran p.async p.attempts h t ∧ Finished p.async t

theorem verified {helpers p} (ok : verify helpers p = true) : Passed helpers p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1.1,?_,?_,?_⟩
  · intro bad
    have empty := ok.1.2
    rw [bad] at empty
    cases empty
  · intro k;cases k <;> decide
  · have e := ok.2
    cases b : begin p with
    | none => rw [b] at e;cases e
    | some h =>
      rw [b,Option.bind_some] at e
      cases c : sequence p.async p.attempts h with
      | none => rw [c] at e; cases e
      | some t =>
        rw [c] at e
        refine ⟨h,t,rfl,?_,executed c,finished e⟩
        intro ordinary has strict
        rw [begin,ordinary,has] at b
        exact GlobalVar.introduced b strict

end JsProof.Test262.UsingInvalid
