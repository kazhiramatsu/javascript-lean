import Test262BlockLeaveExit

/-!
One activation and the remaining control transfer. The optional global empty function is allocated outside the argument's scope. Its lexical context is entered exactly once and restored before the required observation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BlockLeave
open Values (Text Number)
open GeneratorMeta (V key ascii num str unpack repack)
open BlockBindings (Binder Literal Atom Expr Event Op Cmd Exit Exec run run_iff restore literal noneCmd sequence)
open AnnexProperty (allowed permit)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)

structure Program where
  helper : Bool
  locals : List Binder := []
  before : Cmd
  middle : Middle := .straight
  after : Cmd := noneCmd
  probes : Nat := 1
  deriving Lean.ToExpr

def setup (strict helper : Bool) : Option Frame :=
  let s := BlockBindings.initial strict
  if helper then (s.push ⟨"f",false⟩).saveFunction else some s

def evaluate (strict : Bool) (p : Program) : Option Frame := do
  let global ← setup strict p.helper
  let (.normal,s) ← run p.before (global.openBlock p.locals) | none
  let t ← execute s p.middle
  let (.normal,u) ← run p.after t | none
  guard (BlockBindings.tests u.log = p.probes)
  guard (BlockBindings.calls u.log = if p.helper then 1 else 0)
  pure (restore global u)

structure Path (strict : Bool) (p : Program) (g s t u : Frame) : Prop where
  start : setup strict p.helper = some g
  before : Exec p.before (g.openBlock p.locals) .normal s
  cross : Cross s p.middle t
  after : Exec p.after t .normal u
  tests : BlockBindings.tests u.log = p.probes
  calls : BlockBindings.calls u.log = if p.helper then 1 else 0

def Effects (strict : Bool) (p : Program) (v : Frame) :=
  ∃ g s t u, Path strict p g s t u ∧ v = restore g u

theorem evaluate_iff {strict p v} :
    evaluate strict p = some v ↔ Effects strict p v := by
  constructor
  · intro ok
    obtain ⟨g,start,ok⟩ := unpack ok
    obtain ⟨⟨c,s⟩,before,ok⟩ := unpack ok
    cases c <;> try cases ok; done
    obtain ⟨t,cross,ok⟩ := unpack ok
    obtain ⟨⟨d,u⟩,after,ok⟩ := unpack ok
    cases d <;> try cases ok; done
    obtain ⟨_,checks,ok⟩ := unpack ok
    obtain ⟨_,calls,ok⟩ := unpack ok
    cases ok
    exact ⟨g,s,t,u,⟨start,run_iff.mp before,cross_iff.mp cross,run_iff.mp after,
      allowed checks,allowed calls⟩,rfl⟩
  · rintro ⟨g,s,t,u,w,rfl⟩
    exact repack w.start (repack w.before.run_eq (repack (cross_iff.mpr w.cross)
      (repack w.after.run_eq (repack (permit w.tests) (repack (permit w.calls) rfl)))))

theorem Path.restoration {strict p g s t u} (w : Path strict p g s t u) :
    s.env.active = (g.openBlock p.locals).env.active ∧ t.env.active = s.env.active ∧
    u.env.active = t.env.active ∧ (restore g u).env.active = g.env.active ∧
    (restore g u).env.memory = u.env.memory := by
  exact ⟨w.before.frame.scope,w.cross.frame.scope,w.after.frame.scope,rfl,rfl⟩

theorem Path.with_call {strict p g s t u} (w : Path strict p g s t u) (has : p.helper = true) :
    (∃ k, g.nested = some ⟨k,[⟨"f",0,false⟩]⟩) ∧
    BlockBindings.calls u.log = 1 := by
  have start := w.start
  rw [setup,has] at start
  obtain ⟨k,saved,_⟩ := BlockBindings.saved start
  exact ⟨⟨k,saved⟩,by rw [w.calls,has];rfl⟩

def accepted (strict : Bool) (p : Program) := (evaluate strict p).isSome

theorem accepted_iff {strict p} : accepted strict p = true ↔ ∃ v, Effects strict p v := by
  constructor
  · intro ok
    cases h : evaluate strict p with
    | some v => exact ⟨v,evaluate_iff.mp h⟩
    | none => rw [accepted,h] at ok; cases ok
  · rintro ⟨v,w⟩
    rw [accepted,evaluate_iff.mpr w]
    rfl

def check (p : Program) := accepted false p && accepted true p

theorem check_iff {p} : check p = true ↔ ∀ strict, ∃ v, Effects strict p v := by
  rw [check,Bool.and_eq_true,accepted_iff,accepted_iff]
  exact ⟨fun ⟨a,b⟩ m => by cases m; exact a; exact b,fun h => ⟨h false,h true⟩⟩

end JsProof.Test262.BlockLeave
