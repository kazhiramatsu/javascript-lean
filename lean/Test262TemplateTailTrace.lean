import Test262TemplateTailStep

/-!
Tail transfers preserve the closure, strict receiver and continuation. A finite trace is deterministic, including the exact number of activations needed. The proof for arbitrary safe integer inputs uses induction rather than evaluating a fixed long recursion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateTail
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open AnnexProperty (allowed permit)
open ArrowBindings (Store)
open TemplateValues.Template (Site State Entry Request Live request request_iff base)
open TemplateValues.Template (Parts)
open TemplateCache (advance identity Advance Coherent)
open TemplateCache.Invoke (closure allocated)
open TemplateCache (assign global Apart)
open ArrowBindings (property property_observed)

open FunctionReturn (fetch initializeNames)
open Objects.Assign (indexKey lengthKey)
open Compound.ArithmeticNumber (sum)
open Values.Binary64 (integer_bound pack_fields infinity signBit)

structure Preserves (c t : Context) : Prop where
  function : t.function = c.function
  lexical : t.bindings.captured = c.bindings.captured
  undefined : t.receiver = .undef ∧ t.receiver = c.receiver
  continuation : t.stack = c.stack
  strict : t.bindings.strict = true

theorem contexts (p w u ks a b n m) :
    Preserves (current p w ks a n) (current p u ks b m) :=
  ⟨Eq.refl (.object (setup p).1 : V),Eq.refl (captured p false),
    ⟨Eq.refl (Objects.Value.undef),Eq.refl (Objects.Value.undef)⟩,Eq.refl (Label.f::ks),
    Eq.refl true⟩

theorem Transfer.keeps (moved : Transfer p c t) : Preserves c t := by
  cases moved with
  | proper w ks a n =>
    exact contexts p w (hot p).2 ks a (.object (hot p).1) (n+1) n

theorem Transfer.bounded (moved : Transfer p c t) :
    ∃ ks, c.stack = .f::ks ∧
    perform (stages p [.getTemplate,.subtract,.release]) c.stack = some ks ∧
    Within (ks.length+p.extra) (schedule p) c.stack t.stack := by
  cases moved with
  | proper w ks a n _ _ _ _ _ freed peak => exact ⟨ks,rfl,freed,peak⟩

inductive Completes (p : Program) : Context → Nat → Stop → Prop where
  | terminal : step p c = some (.done out) → Completes p c 0 out
  | next : Transfer p c t → Completes p t n out → Completes p c (n+1) out

/-- Fuel counts body activations, including the final base case.
A shortage is an interpreter outcome, never a JavaScript exception. -/
def run (p : Program) : Nat → Context → Option Stop
  | 0,_ => none
  | n+1,c => do
    match ← step p c with
    | .next t => run p n t
    | .done z => pure z

theorem Completes.sufficient (path : Completes p c n z) {fuel} (enough : n < fuel) :
    run p fuel c = some z := by
  induction path generalizing fuel with
  | terminal done =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ enough)
    | succ => exact repack done rfl
  | next move _ ih =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ enough)
    | succ => exact repack move.stepResult (ih (Nat.lt_of_succ_lt_succ enough))

theorem Completes.insufficient (path : Completes p c n z) {fuel} (small : fuel ≤ n) :
    run p fuel c = none := by
  induction path generalizing fuel with
  | terminal =>
    cases Nat.eq_zero_of_le_zero small
    rfl
  | next move _ ih =>
    cases fuel with
    | zero => rfl
    | succ =>
      rw [run,move.stepResult]
      exact ih (Nat.le_of_succ_le_succ small)

theorem Completes.exact (path : Completes p c n z) (fuel : Nat) :
    run p fuel c = if n < fuel then some z else none := by
  split
  · exact path.sufficient (by assumption)
  · exact path.insufficient (Nat.le_of_not_gt (by assumption))

theorem Completes.unique (left : Completes p c n z) (right : Completes p c m u) :
    n = m ∧ z = u := by
  have comparison : ∀ {x y s t}, Completes p c x s → Completes p c y t → y ≤ x := by
    intro x y s t one two
    apply Nat.le_of_not_gt
    intro smaller
    have ok := one.sufficient smaller
    have no := two.insufficient (Nat.le_refl _)
    exact nomatch no.symm.trans ok
  have eq := Nat.le_antisymm (comparison right left) (comparison left right)
  cases eq
  exact ⟨rfl,Option.some.inj ((left.sufficient (Nat.lt_succ_self _)).symm.trans
    (right.sufficient (Nat.lt_succ_self _)))⟩

def finalWorld (p : Program) (w : State) : Nat → State
  | 0 => w
  | _+1 => (hot p).2

theorem all_inputs (ready : Ready p w) (ks a) (safe : n ≤ limit) :
    Completes p (current p w ks a n) n (last p (finalWorld p w n) ks) := by
  induction n generalizing w a with
  | zero => exact .terminal (stop _ _ _ _)
  | succ n ih =>
    have next := ih (w := (hot p).2) (a := Objects.Value.object (hot p).1) (.inr rfl)
      (Nat.le_of_succ_le safe)
    have done := Completes.next (transferred ready ks a safe) next
    cases n <;> exact done

end JsProof.Test262.TemplateTail
