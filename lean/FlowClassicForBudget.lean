import FlowClassicForFinish

/-!
A reusable bounded execution can return early with fuel to spare.
It executes the same instructions as the recursive VM, including
the last false test. The bound does not select the finishing phase.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
variable {S I O : Type} {s t : S} {n : Nat}


open Flow.LinearRecurrence (Decision)

def settle (next : Flow.LinearRecurrence.Step S I O) : Nat → Decision O I → Code S O
  | _,.inl out => .done out
  | 0,.inr _ => .blocked "head budget exceeded"
  | k+1,.inr input => (next input).bind (settle next k)

variable {next : Flow.LinearRecurrence.Step S I O} {fuel : Nat} {q : Decision O I} {out : O}

theorem settle_complete (path : Flow.LinearRecurrence.Path next q s n out t) (enough : n ≤ fuel) :
    Trace (settle next fuel q) s out t := by
  induction path generalizing fuel with
  | done => rw [settle]; exact done_iff.mpr ⟨rfl,rfl⟩
  | next hit _ ih =>
    cases fuel with
    | zero => cases enough
    | succ =>
      rw [settle]
      exact bind_iff.mpr ⟨_,_,trace_iff.mpr hit,ih (Nat.le_of_succ_le_succ enough)⟩

theorem settle_iff :
    Trace (settle next fuel q) s out t ↔ ∃ n, n ≤ fuel ∧ Flow.LinearRecurrence.Path next q s n out t := by
  refine ⟨?_,fun ⟨_,enough,path⟩ => settle_complete path enough⟩
  induction fuel generalizing s q with
  | zero =>
    cases q with
    | inl =>
      intro tr
      obtain ⟨rfl,rfl⟩ := done_iff.mp tr
      exact ⟨0,Nat.zero_le _,.done⟩
    | inr =>
      rw [Trace,trace_iff,settle]
      intro h; cases h
  | succ fuel ih =>
    cases q with
    | inl =>
      intro tr
      obtain ⟨rfl,rfl⟩ := done_iff.mp tr
      exact ⟨0,Nat.zero_le _,.done⟩
    | inr =>
      rw [settle,bind_iff]
      rintro ⟨decision,u,front,tail⟩
      obtain ⟨k,le,path⟩ := ih tail
      exact ⟨k+1,Nat.succ_le_succ le,.next (trace_iff.mp front) path⟩

def within (a : Actions S) (labels : List String) (budget : Nat) : Code S Answer :=
  (enter a).bind (settle (step a labels) budget)

variable {a : Actions S} {m : ClassicFor.Loop S} {labels : List String}
  {r : ClassicFor.Final S}

theorem within_iff :
    Trace (within a labels fuel) s (r.phase,r.exit) r.state ↔
      ∃ n, n ≤ fuel ∧ Execution a labels n s r := by
  rw [within,bind_iff]
  constructor
  · rintro ⟨q,u,first,last⟩
    obtain ⟨n,le,path⟩ := settle_iff.mp last
    exact ⟨n,le,Flow.LinearRecurrence.start_iff.mpr ⟨q,u,trace_iff.mp first,path⟩⟩
  · rintro ⟨n,le,exec⟩
    obtain ⟨q,u,start,path⟩ := Flow.LinearRecurrence.start_iff.mp exec
    exact ⟨q,u,trace_iff.mpr start,settle_complete path le⟩

theorem within_eq (h : Models a m) :
    Trace (within a labels fuel) s (r.phase,r.exit) r.state ↔
      ClassicFor.run m labels fuel s = some r :=
  within_iff.trans (bounded h).symm

end JsProof.Test262.ClassicForComposition
