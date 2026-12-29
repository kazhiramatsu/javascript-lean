import Test262AtomicViewsLayout

/-!
Executable certificates remember only the latest shared location and the
private comparison word. The next module shows that this finite information
suffices to replay every accepted observation in arbitrary real backing bytes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicViews
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Read)
open Objects.TypedArrays (Element View Witness Fixed)
open Objects.DataViews (Bytes Span Format residue)
open TypedArrayResize (format)
open AtomicCell (Scalar Step Reply Record Transfer Serial lane)

inductive Expect where
  | discard
  | literal (value : Scalar) (label : Text)
  | control (label : Text)
  deriving Lean.ToExpr, Repr

inductive Instruction where
  | sample (x : Scalar)
  | shared (i : Nat) (step : Step) (result : Expect)
  deriving Lean.ToExpr, Repr

def Instruction.assertion : Instruction → Bool
  | .shared _ _ (.literal ..) | .shared _ _ (.control _) => true
  | _ => false

/-- A missing entry stands for unknown prior bytes. Even if the address
was accessed earlier, an untracked read fails closed. A full-width write
may establish the first known value without using the previous bytes. -/
structure Cache where
  active : Option (Nat × Nat) := none
  sample : Option Nat := none

def Cache.observe (k : Cache) (i : Nat) : Option Nat := do
  let (j,w) ← k.active
  guard (j = i)
  pure w

def Cache.input (k : Cache) (i : Nat) : Step → Option Nat
  | .write _ _ => some 0
  | _ => k.observe i

def Expect.check (k : Cache) (f : Format) (n : Int) : Expect → Bool
  | .discard => true
  | .literal x _ => AtomicCell.expected f n x
  | .control _ =>
    match k.sample with
    | none => false
    | some w => decide (n = f.interpret w)

def update (e : Element) (k : Cache) : Instruction → Option Cache
  | .sample x => do
    let r ← AtomicCell.transfer (format e) 0 (.write false x)
    pure {k with sample := some r.word}
  | .shared i step claim => do
    guard (i < 20)
    let before ← k.input i step
    let r ← AtomicCell.transfer (format e) before step
    guard (claim.check k (format e) r.result)
    pure {k with active := some (i,r.word)}

inductive Updated (e : Element) (k : Cache) : Instruction → Cache → Prop where
  | sample : Transfer (format e) 0 (.write false x) r →
      Updated e k (.sample x) {k with sample := some r.word}
  | shared : i < 20 → k.input i step = some before →
      Transfer (format e) before step r → claim.check k (format e) r.result = true →
      Updated e k (.shared i step claim) {k with active := some (i,r.word)}

theorem update_iff : update e k action = some next ↔ Updated e k action next := by
  constructor
  · intro ok
    cases action with
    | sample x =>
      obtain ⟨_,got,last⟩ := unpack ok
      cases last
      exact .sample (AtomicCell.transfer_iff.mp got)
    | shared i step claim =>
      rw [update] at ok
      obtain ⟨_,bound,rest⟩ := unpack ok
      obtain ⟨_,prior,rest⟩ := unpack rest
      obtain ⟨r,transfer,rest⟩ := unpack rest
      obtain ⟨_,check,last⟩ := unpack rest
      cases last
      have small : i < 20 := by
        by_cases good : i < 20
        · exact good
        · rw [guard,ite_eq_right good] at bound; cases bound
      have valid : claim.check k (format e) r.result = true := by
        rw [guard] at check
        split at check
        next h => exact h
        next => cases check
      exact .shared small prior (AtomicCell.transfer_iff.mp transfer) valid
  · intro ok
    cases ok with
    | sample transfer => rw [update,AtomicCell.transfer_iff.mpr transfer]; rfl
    | shared bound prior transfer check =>
      rw [update,guard,ite_eq_left bound,prior]
      exact repack rfl (repack rfl (repack (AtomicCell.transfer_iff.mpr transfer)
        (repack (show guard _ = some () from by rw [guard,ite_eq_left check];rfl) rfl)))

def execute (e : Element) (k : Cache) : List Instruction → Option Cache
  | [] => some k
  | op::ops => do execute e (← update e k op) ops

inductive Executed (e : Element) : Cache → List Instruction → Cache → Prop where
  | nil : Executed e k [] k
  | cons : Updated e k op t → Executed e t ops u → Executed e k (op::ops) u

theorem execute_iff : execute e k ops = some t ↔ Executed e k ops t := by
  constructor
  · intro ok
    induction ops generalizing k with
    | nil => cases ok; exact .nil
    | cons _ _ ih =>
      obtain ⟨_,one,tail⟩ := unpack ok
      exact .cons (update_iff.mp one) (ih tail)
  · intro ok
    induction ok with
    | nil => rfl
    | cons one _ ih => exact repack (update_iff.mpr one) ih

end JsProof.Test262.AtomicViews
