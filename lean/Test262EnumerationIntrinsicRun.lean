import Test262EnumerationIntrinsicAbrupt

set_option backward.match.sparseCases false
namespace JsProof.Test262.EnumerationIntrinsic

inductive Program where
  | tamper (p : Test)
  | abrupt (a : Abrupt)
  deriving Repr, Lean.ToExpr

def Program.dynamic : Program → Bool
  | .tamper ⟨_,.object (.dynamic _) _,_,_,_⟩ => true
  | _ => false

def evaluate : Program → Option World
  | .tamper p => test p
  | .abrupt a => abort a

def check (_ : DescriptorScripts.Modes) (dynamic : Bool) (p : Program) : Bool :=
  (p.dynamic == dynamic) && (evaluate p).isSome

def Verified (dynamic : Bool) (p : Program) : Prop :=
  p.dynamic = dynamic ∧ ∃ t, match p with
  | .tamper test => Succeeded test t
  | .abrupt a => Aborted a t

theorem verified {m dynamic p} (ok : check m dynamic p = true) :
    Verified dynamic p := by
  obtain ⟨host,passed⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨eq_of_beq host,?_⟩
  cases done : evaluate p with
  | none => rw [done] at passed; cases passed
  | some t =>
    refine ⟨t,?_⟩
    cases p with
    | tamper => exact succeeded done
    | abrupt => exact aborted done

end JsProof.Test262.EnumerationIntrinsic
