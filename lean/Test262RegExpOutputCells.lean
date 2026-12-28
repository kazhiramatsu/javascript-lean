import Test262RegExpSweepBindings
import Test262GlobalNames

/-! Hoist three distinct Script variables and initialize the
receiver and subject before evaluating the comparison. Assignment
replaces the initial boolean before the final assertion reads it. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpOutput
open Objects
open Values (Text)
open TopLevel (Env globalWrite)
open RegExpSweep (Ready Names Declared Read Written start vacant declare vacant_bound text)

def fresh (x : Names) : Bool :=
  match declare [x.s,x.r,x.k] start with
  | none => false
  | some e => decide (x.s ≠ x.r ∧ x.s ≠ x.k ∧ x.r ≠ x.k) &&
    vacant e x.s && vacant e x.r && vacant e x.k

theorem ready (ok : fresh x = true) : ∃ e, Declared [x.s,x.r,x.k] start e ∧ Ready x e := by
  unfold fresh at ok
  split at ok
  next => cases ok
  next e decl =>
    obtain ⟨ok,k⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ok,r⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨sep,s⟩ := Bool.and_eq_true_iff.mp ok
    have distinct := of_decide_eq_true sep
    exact ⟨e,RegExpSweep.declared decl,distinct,vacant_bound s,vacant_bound r,
      vacant_bound k⟩

def flag (b : Bool) := Objects.Value.primitive (.flag b)

structure Cells (x : Names) (s : Text) (i : Nat) (seed final : Bool) : Prop where
  history : ∃ e a b c d, Declared [x.s,x.r,x.k] start e ∧
    Written e x.s (text s) a ∧ Written a x.r (.object i) b ∧ Written b x.k (flag seed) c ∧
    Read c x.r (.object i) ∧ Read c x.s (text s) ∧
    Written c x.k (flag final) d ∧ Read d x.k (flag final)

theorem stored (ok : fresh x = true) (s : Text) (i : Nat) (seed final : Bool) :
    Cells x s i seed final := by
  obtain ⟨e,decl,ok⟩ := ready ok
  obtain ⟨sr,sk,rk⟩ := ok.separate
  obtain ⟨wa,input⟩ := ok.input.write (text s)
  obtain ⟨wb,rx⟩ := (ok.receiver.keep (Ne.symm sr) (text s)).write (.object i)
  obtain ⟨wc,cell⟩ := ((ok.count.keep (Ne.symm sk) (text s)).keep (Ne.symm rk) (.object i)).write (flag seed)
  obtain ⟨wd,done⟩ := cell.write (flag final)
  exact ⟨e,_,_,_,_,decl,wa,wb,wc,(rx.keep rk _).read,((input.keep sr _).keep sk _).read,wd,done.read⟩

end JsProof.Test262.RegExpOutput
