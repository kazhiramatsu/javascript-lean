import Test262SmClassLabels

/-!
Joint token and heap checkpoints for long class sequences. Every boundary is a closed kernel equality on the original operations. A complete chain implies acceptance by the unchanged parser and evaluator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassLabels
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SmSuperSpread (cls)

open SmSuperDispatch (number)

open Objects.Iteration
open SmClassMembers (Entry Constructor Definition Body Defined define define_iff dataFn dataFn_iff held same endCheck)
open SmClassMembers (Closure)


deriving instance Lean.ToExpr for World

/-- Each cut includes the full input suffix, so ASI and lookahead see
exactly the same token as in the unpartitioned reader. -/
def segment : Nat → Tokens → Option (Program × Tokens)
  | 0,t => some ([],t)
  | _+1,[] => some ([],[])
  | n+1,t => do
    let (c,u) ← statement t
    let (p,v) ← segment n u
    pure (c::p,v)

theorem segment_join {n m t p u q}
    (checked : segment n t = some (p,u))
    (rest : commands m u = some q) :
    commands (n+m) t = some (p++q) := by
  induction n generalizing t p with
  | zero =>
    cases checked
    rw [Nat.zero_add]
    exact rest
  | succ n ih =>
    rw [Nat.succ_add]
    cases t with
    | nil =>
      cases checked
      cases m with
      | zero => cases rest
      | succ m => cases rest;rfl
    | cons a t =>
      change (do
        let (c,w) ← statement (a::t)
        let (ps,v) ← segment n w
        pure (c::ps,v)) = some (p,u) at checked
      obtain ⟨⟨c,w⟩,first,checked⟩ := unpack checked
      obtain ⟨⟨ps,v⟩,more,checked⟩ := unpack checked
      cases checked
      change (do
        let (x,ts) ← statement (a::t)
        let xs ← commands (n+m) ts
        pure (x::xs)) = _
      exact repack first (repack (ih more) rfl)

structure Fragment where
  input : Tokens
  before : World
  code : Program
  deriving Lean.ToExpr

structure Complete (n : Nat) (t : Tokens) (h : World) (p : Program) : Prop where
  parsed : commands n t = some p
  run : ∃ u, Executed h p u ∧ u.helper = true

theorem Complete.add {n m t h p u k q}
    (read : segment n t = some (p,u))
    (action : execute h p = some k)
    (next : Complete m u k q) : Complete (n+m) t h (p++q) := by
  obtain ⟨_,runs,last⟩ := next.run
  exact ⟨segment_join read next.parsed,_,(execute_iff.mp action).append runs,last⟩

theorem Complete.nil {h : World} (ok : h.helper = true) :
    Complete 1 [] h [] := ⟨rfl,h,.nil,ok⟩

def ending (p : Program) := match p.getLast? with
  | some (.check _) => true
  | _ => false

theorem checked {t u p}
    (head : take content t = some u)
    (done : Complete 96 u initial p)
    (ends : ending p = true) : parse t = some p ∧ approved p = true := by
  refine ⟨?_,approved_iff.mpr done.run⟩
  unfold parse
  refine repack head (repack done.parsed ?_)
  unfold ending at ends
  cases h : p.getLast? with
  | none => rw [h] at ends;cases ends
  | some c =>
    rw [h] at ends
    cases c <;> first | rfl | cases ends

end JsProof.Test262.SmClassLabels
