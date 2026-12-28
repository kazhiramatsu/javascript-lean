import Test262BlockLeaveRepeat

/-!
Loop evidence and target-sensitive jump handling. A continue with another target cannot satisfy the local transfer. A skipped statement never contributes a probe or effect.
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

theorem Turns.frame {p s t n} (ok : Turns p n s t) :
    BlockBindings.Stable s t ∧ s.env.next + n ≤ t.env.next ∧
    test t "i" p.limit = some false := by
  induction ok with
  | stop last => exact ⟨.refl _,Nat.le_refl _,last⟩
  | @more a b u v n _ testTrue body _ tick _ ih =>
    refine ⟨(body.frame.trans tick.frame).trans ih.1,?_,ih.2.2⟩
    have fresh := body.scope_supply
    rw [Nat.add_comm n 1,← Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.le_trans fresh tick.frame.supply) n)
      ih.2.1

theorem increment_write {s t} (ok : Exec increment s .normal t) :
    ∃ old next, s.load "i" = some old ∧ ObjectBox.plus old (num 1) = some next ∧
      s.store "i" next = some t := by
  have h := ok.run_eq
  obtain ⟨v,value,h⟩ := unpack h
  obtain ⟨u,store,h⟩ := unpack h
  obtain ⟨before,read,value⟩ := unpack value
  obtain ⟨one,operand,value⟩ := unpack value
  cases h
  cases operand
  exact ⟨before,v,read,value,store⟩

inductive Middle where
  | straight
  | jump (continuing : Bool) (label : String) (body : Cmd)
  | counted (loop : Counted)
  deriving Lean.ToExpr

def execute (s : Frame) : Middle → Option Frame
  | .straight => some s
  | .jump cont label body => do
    let (.jump k dest,t) ← run body s | none
    guard (cont = k ∧ label = dest)
    pure t
  | .counted p => repeatLoop p p.limit s

def Cross (s : Frame) (m : Middle) (t : Frame) : Prop :=
  match m with
  | .straight => s = t
  | .jump cont label body => Exec body s (.jump cont label) t
  | .counted p => Turns p p.limit s t

theorem cross_iff {s m t} : execute s m = some t ↔ Cross s m t := by
  cases m with
  | straight => exact ⟨Option.some.inj,congrArg some⟩
  | counted p => exact repeat_iff
  | jump cont label body =>
    constructor
    · intro ok
      obtain ⟨⟨c,u⟩,run,ok⟩ := unpack ok
      cases c with
      | jump k dest =>
        obtain ⟨_,matchesTarget,ok⟩ := unpack ok
        cases ok
        obtain ⟨rfl,rfl⟩ := allowed matchesTarget
        exact run_iff.mp run
      | _ => cases ok
    · intro ok
      change Exec body s (.jump cont label) t at ok
      exact repack ok.run_eq (repack (permit ⟨rfl,rfl⟩) rfl)

theorem Cross.frame {s t m} (ok : Cross s m t) : BlockBindings.Stable s t := by
  cases m with
  | counted p => exact (Turns.frame ok).1
  | straight =>
    change s = t at ok
    cases ok
    exact .refl _
  | jump => exact BlockBindings.Exec.frame ok

theorem jump_skips {s cont label after} :
    Exec (.seq (.step (.jump cont label)) after) s (.jump cont label) s :=
  .stop (.step rfl) rfl

end JsProof.Test262.BlockLeave
