import Test262RegExpSequenceLoop

/-! Three fresh slots receive the two array references and the
loop index. Reads of array elements and the later input expression
are justified in their own environments, before and after publication. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSequence
open Objects
open TopLevel (Env globalWrite)
open RegExpSweep (Ready Written Read vacant vacant_bound num)
open RegExpArray (Pair Expected)

def reserved (x : Names) (e : Env) :=
  decide (x.s ≠ x.r ∧ x.s ≠ x.k ∧ x.r ≠ x.k) &&
    vacant e x.s && vacant e x.r && vacant e x.k

theorem ready (ok : reserved x e = true) : Ready x e := by
  obtain ⟨ok,k⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ok,r⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨sep,s⟩ := Bool.and_eq_true_iff.mp ok
  have separate := of_decide_eq_true sep
  exact ⟨separate,vacant_bound s,vacant_bound r,vacant_bound k⟩

structure Published (x : Names) (e : Env) (p : Pair) (goal : Target) (y : Expected)
    (u : Env) : Prop where
  order : ∃ a b, Written e x.s (.object p.actual) a ∧
    Evaluated a goal.entries y.entries ∧ Written a x.r (.object p.expected) b ∧
    ReadExpr b goal.subject y.input ∧ y.index = .number (.ofNat goal.index) ∧
    Read b x.s (.object p.actual) ∧ Read b x.r (.object p.expected) ∧
    Written b x.k (num 0) u
  loop : Frame x p u 0

theorem published (ok : Ready x e) (read : Chosen e goal y) (p : Pair) :
    ∃ u, Published x e p goal y u := by
  obtain ⟨sr,sk,rk⟩ := ok.separate
  obtain ⟨wa,out⟩ := ok.input.write (.object p.actual)
  have vacant := ok.receiver.keep (Ne.symm sr) (.object p.actual)
  obtain ⟨wb,arr⟩ := vacant.write (.object p.expected)
  have left := out.keep sr (.object p.expected)
  obtain ⟨wc,index⟩ := ((ok.count.keep (Ne.symm sk) (.object p.actual)).keep
    (Ne.symm rk) (.object p.expected)).write (num 0)
  exact ⟨_,⟨⟨_,_,wa,read.1.keep ok.input _,wb,(read.2.1.keep ok.input _).keep vacant _,
    read.2.2.1,left.read,arr.read,wc⟩,ok.separate,left.keep sk _,arr.keep rk _,index⟩⟩

end JsProof.Test262.RegExpSequence
