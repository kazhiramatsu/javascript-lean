import Test262RegExpPunctuationInput

/-! The body var is declared before the first loop condition.
Each assignment overwrites only the prior array reference. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpPunctuation
open Objects
open Values (Text)
open TopLevel (Env globalWrite)
open RegExpSweep (Names Registers Ready Declared declare start vacant vacant_bound Bound
  Read Written Separate text num)

def keys (x : Names) := [x.s,x.k,x.r]

def fresh (x : Names) :=
  match declare (keys x) start with
  | none => false
  | some e => decide (x.s ≠ x.r ∧ x.s ≠ x.k ∧ x.r ≠ x.k) &&
     vacant e x.s && vacant e x.r && vacant e x.k

theorem declared (ok : fresh x = true) : ∃ e, Declared (keys x) start e ∧ Ready x e := by
  unfold fresh at ok
  split at ok
  next => cases ok
  next e hit =>
    obtain ⟨abc,count⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ab,arr⟩ := Bool.and_eq_true_iff.mp abc
    obtain ⟨different,source⟩ := Bool.and_eq_true_iff.mp ab
    have apart := of_decide_eq_true different
    exact ⟨e,RegExpSweep.declared hit,apart,vacant_bound source,
      vacant_bound arr,vacant_bound count⟩

structure Enter (x : Names) (s : Text) (k : Nat) (e : Env) : Prop where
  distinct : Separate x
  source : Bound e x.s (text s)
  index : Bound e x.k (num k)
  result : ∃ old, Bound e x.r old

theorem first (ok : Ready x e) (s : Text) :
    ∃ a b, Written e x.s (text s) a ∧ Written a x.k (num 0) b ∧ Enter x s 0 b := by
  obtain ⟨sr,sk,rk⟩ := ok.separate
  obtain ⟨left,source⟩ := ok.input.write (text s)
  obtain ⟨right,index⟩ := (ok.count.keep (Ne.symm sk) (text s)).write (num 0)
  exact ⟨_,_,left,right,ok.separate,source.keep sk _,index,_,
    (ok.receiver.keep (Ne.symm sr) _).keep rk _⟩

theorem Enter.bind (known : Enter x s k e) (j : ObjectId) :
    ∃ z, Written e x.r (.object j) z ∧ Registers x s j k z := by
  obtain ⟨_,old⟩ := known.result
  obtain ⟨action,current⟩ := old.write (.object j)
  exact ⟨_,action,known.distinct,known.source.keep known.distinct.1 _,current,
    known.index.keep (Ne.symm known.distinct.2.2) _⟩

theorem reenter (ok : Registers x s j k e) : Enter x s k e :=
  ⟨ok.separate,ok.input,ok.count,_,ok.receiver⟩

end JsProof.Test262.RegExpPunctuation
