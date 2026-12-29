import Test262EvalSpacingSeries
import Test262RelationOrderRead

/-!
The outer Script contains a nonempty sequence of direct eval sites. Keep each cooked argument, assertion and error message. A line break after throw, an indirect callee or trailing statements cannot be accepted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalSpacing
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open BranchSyntaxEval (space skip skip_gap)
open AnnexProperty (allowed permit)

open ComputedReserved.Read (take)
open RelationOrder.Read (string noLine notEqual)

abbrev Tokens := RelationOrder.Tokens
def lex := RelationOrder.lex

namespace Read

def argument (ts : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← string (← take [.word "eval",.lp] ts)
  pure (s,← take [.rp] t)

def conditional (ts : Tokens) : Option (Site × Tokens) := do
  let (arg,t) ← argument (← take [.lp] ts)
  let t ← take [.word "Number",.dot,.word "POSITIVE_INFINITY",.rp,.lc,.word "throw"]
    (← notEqual t)
  noLine t
  let (message,t) ← string (← take [.word "new",.word "Test262Error",.lp] t)
  pure (⟨arg,none,message⟩,← take [.rp,.semi,.rc] t)

def assertion (ts : Tokens) : Option (Site × Tokens) := do
  let (arg,t) ← argument (← take [.dot,.word "sameValue",.lp] ts)
  let (result,t) ← string (← take [.comma] t)
  let (message,t) ← string (← take [.comma] t)
  pure (⟨arg,some result,message⟩,← take [.rp,.semi] t)

def site : Tokens → Option (Site × Tokens)
  | .standard ⟨.word "if",_⟩::t => conditional t
  | .standard ⟨.word "assert",_⟩::t => assertion t
  | _ => none

def all : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (q,t) ← site ts
    pure (q :: (← all n t))

inductive Sites : Tokens → List Site → Prop
  | done : Sites [] []
  | more : site ts = some (q,t) → Sites t qs → Sites ts (q::qs)

theorem sites_iff {n ts p} : all n ts = some p ↔ Sites ts p ∧ p.length ≤ n := by
  induction n generalizing ts p with
  | zero =>
    cases ts with
    | nil =>
      constructor
      · intro ok; cases ok; exact ⟨.done,.refl⟩
      · rintro ⟨ok,_⟩
        cases ok with
        | done => rfl
        | more bad _ => cases bad
    | cons c cs =>
      constructor
      · intro bad; cases bad
      · rintro ⟨ok,len⟩; cases ok; cases len
  | succ n ih =>
    cases ts with
    | nil =>
      constructor
      · intro ok; cases ok; exact ⟨.done,Nat.zero_le _⟩
      · rintro ⟨ok,_⟩
        cases ok with
        | done => rfl
        | more bad _ => cases bad
    | cons c cs =>
      constructor
      · intro ok
        obtain ⟨⟨q,t⟩,first,ok⟩ := unpack ok
        obtain ⟨qs,rest,ok⟩ := unpack ok
        cases ok
        exact ⟨.more first (ih.mp rest).1,Nat.succ_le_succ (ih.mp rest).2⟩
      · rintro ⟨ok,len⟩
        cases ok with
        | more first rest =>
          exact repack first (repack (ih.mpr ⟨rest,Nat.le_of_succ_le_succ len⟩) rfl)

end Read

def parse := Read.all 32

theorem parse_iff : parse ts = some p ↔ Read.Sites ts p ∧ p.length ≤ 32 :=
  Read.sites_iff

end JsProof.Test262.EvalSpacing
