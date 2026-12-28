import Test262TryForInBody

/-!
An explicit membership walk witnesses each loop, including the exact prefix, no repeated key and preservation of the failure monitor. A lookup-triggered throw must really occur. Outer catch handlers run on the outgoing loop state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryForIn
open GeneratorMeta (unpack repack)
open TryLoop (Stmt Store Scope Code Monitored compile)

def Suite.require (b : Suite) (r : TryFlow.Result TryLoop.Value) : Bool :=
  match b,r with
  | .statements _,_ => true
  | .trigger _ msg,.thrown (.text payload) => decide (msg = payload)
  | _,_ => false

def loop (ctx : Context) (b : Suite) : Code := fun scope s => do
  let out ← complete (b.run ctx scope) ctx.keys .undef s
  guard (b.require out.outcome.1)
  pure out.outcome

def Visited (ctx : Context) (b : Suite) (scope : Scope) (s : Store)
    (out : TryFlow.Outcome Store TryLoop.Value) :=
  ∃ ks, Visit ctx.heap (b.run ctx scope) (Objects.ForIn.start ctx.array)
    .undef s ⟨ks,out⟩ ∧ b.require out.1 = true ∧ ks.Nodup ∧
    (∃ tail, indices = ks ++ tail) ∧ s.failed ≤ out.2.failed

theorem loop_iff {ctx : Context} (valid : ctx.Valid) {b scope s out} :
    loop ctx b scope s = some out ↔ Visited ctx b scope s out := by
  constructor
  · intro ok
    obtain ⟨⟨ks,t⟩,ran,ok⟩ := unpack ok
    obtain ⟨_,good,last⟩ := unpack ok
    cases last
    have walk := (visit_iff valid.1).mp ran
    have seg := walk.initial_segment valid.1
    rw [valid.2] at seg
    unfold guard at good
    split at good
    · exact ⟨ks,walk,by assumption,walk.distinct.1,seg,walk.preserve
        (P := Store.failed) (b.safe ctx scope)⟩
    · cases good
  · rintro ⟨ks,walk,good,_⟩
    refine repack ((visit_iff valid.1).mpr walk) (repack (x := ()) ?_ rfl)
    unfold guard
    rw [ite_eq_left good];rfl

theorem safe_loop {ctx : Context} (valid : ctx.Valid) (b : Suite) : Monitored (loop ctx b) := by
  intro scope s out ok
  obtain ⟨_,_,_,_,_,safe⟩ := (loop_iff valid).mp ok
  exact safe

inductive Command where
  | basic (p : Stmt)
  | plain (b : Suite)
  | wrapped (b : Suite) (param : TryLoop.Parameter) (handler : Stmt)
  deriving Lean.ToExpr

def empty : Stmt := .simple .empty

def Command.run (ctx : Context) : Command → Code
  | .basic p => compile p
  | .plain b => loop ctx b
  | .wrapped b k c =>
    TryLoop.protect (loop ctx b) (.clause (some k)) (compile c) false (compile empty)

def Command.Exec (ctx : Context) (scope : Scope) (s : Store)
    (out : TryFlow.Outcome Store TryLoop.Value) : Command → Prop
  | .basic p => compile p scope s = some out
  | .plain b => Visited ctx b scope s out
  | .wrapped b k c =>
    ∃ r t, Visited ctx b scope {s with tries := s.tries+1} r ∧
      TryFlow.Handled (TryLoop.handler (.clause (some k)) (compile c) scope) r t ∧
      TryFlow.Cleaned .undef none t out

theorem command_iff {ctx : Context} (valid : ctx.Valid) {scope s out cmd} :
    Command.run ctx cmd scope s = some out ↔ Command.Exec ctx scope s out cmd := by
  cases cmd with
  | basic => exact Iff.rfl
  | plain => exact loop_iff valid
  | wrapped =>
    rw [Command.run,TryLoop.protect_iff]
    constructor
    · rintro ⟨r,t,hit,h,f⟩
      exact ⟨r,t,(loop_iff valid).mp hit,h,f⟩
    · rintro ⟨r,t,hit,h,f⟩
      exact ⟨r,t,(loop_iff valid).mpr hit,h,f⟩

theorem Command.safe {ctx : Context} (valid : ctx.Valid) (cmd : Command) :
    Monitored (cmd.run ctx) := by
  cases cmd with
  | basic => exact TryLoop.monitored _
  | plain => exact safe_loop valid _
  | wrapped b k c =>
    exact TryLoop.monitored_protect (safe_loop valid b) (TryLoop.monitored c)
      (TryLoop.monitored empty) (.clause (some k)) false

end JsProof.Test262.TryForIn
