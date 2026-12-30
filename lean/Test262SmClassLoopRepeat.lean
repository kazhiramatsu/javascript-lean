import Test262SmClassLoopStep

/-!
Induction over the exact iteration count. Carry the previous heap through the next NewExpression. The counter uses exact binary64 comparisons and representable integer successors, so no loop unrolling is needed during source replay.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassLoop
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open Classes.Derived (Answer State Why ErrorKind Exit)

open SmIntrinsicError (Kind Checked Ready next)
open TryCatch (World)


open Values (Number)

-- The post-increment has an exactly representable successor throughout.
structure Advance (i n : Nat) : Prop where
  before : i < n
  guard : (Number.ofNat i).lt (Number.ofNat n) = true
  old : (Number.ofNat i).finiteUnits = some (false,i * 2^1074)
  sum : (Number.ofNat (i+1)).finiteUnits = some (false,i * 2^1074 + 2^1074)

theorem advance {i n : Nat} (inside : i < n) (limit : n ≤ 2^53) : Advance i n := by
  have old := Nat.le_trans (Nat.le_of_lt inside) limit
  have inc := Number.natural_exact (n:=i+1) (Nat.le_trans inside limit)
  rw [Nat.succ_mul] at inc
  exact ⟨inside,(Number.natural_lt old limit).trans (decide_eq_true inside),
    Number.natural_exact old,inc⟩

inductive Steps (p : Program) : Nat → Nat → Snapshot → Snapshot → Prop
  | stop : (Number.ofNat p.bound).lt (Number.ofNat p.bound) = false →
      Steps p p.bound 0 s s
  | more : Advance i p.bound → Step p i s →
      Steps p (i+1) n (s.next p.body) t → Steps p i (n+1) s t

theorem repeated {p : Program} (bound : p.bound ≤ 2^53)
    (checked : errorOf p.body = p.expect.error) (n : Nat) {i : Nat} {s : Snapshot}
    (left : i+n = p.bound) (ready : s.Valid) : ∃ t, Steps p i n s t := by
  induction n generalizing i s with
  | zero =>
    have idx : i = p.bound := left
    rw [idx]
    exact ⟨_,.stop ((Number.natural_lt bound bound).trans
      (decide_eq_false (Nat.lt_irrefl _)))⟩
  | succ n ih =>
    have inc : i+1+n = p.bound := by
      rw [Nat.add_assoc,Nat.add_comm 1]; exact left
    have less : i < p.bound := inc ▸ Nat.le_add_right (i+1) n
    obtain ⟨t,rest⟩ := ih inc (ready.next p.body)
    exact ⟨t,.more (advance less bound) (step checked ready i) rest⟩

theorem Steps.post {p i n s t} (steps : Steps p i n s t) (ok : s.Valid) :
    i+n = p.bound ∧ t.Valid ∧
    (∀ j o, s.frame.env.h.node j = some o → t.frame.env.h.node j = some o) ∧
    (∀ j o, s.errors.node j = some o → t.errors.node j = some o) := by
  induction steps with
  | stop => exact ⟨rfl,ok,fun _ _ h => h,fun _ _ h => h⟩
  | @more i s n t adv hit tail ih =>
    obtain ⟨position,done,keep,errors⟩ := ih (ok.next _)
    have prior : ∀ j o, s.errors.node j = some o → (s.next p.body).errors.node j = some o := by
      intro j o found
      unfold Snapshot.next
      cases errorOf p.body with
      | none => exact found
      | some k => exact Heap.allocate_preserves found k.object
    exact ⟨by rw [Nat.add_assoc,Nat.add_comm 1] at position;exact position,
      done,fun j o old => keep j o (hit.evaluated.older j o old),
      fun j o old => errors j o (prior j o old)⟩

theorem Steps.count {p i n s t} (steps : Steps p i n s t) :
    t.errors.nodes.length = s.errors.nodes.length + (if p.expect.error.isSome then n else 0) ∧
    t.frame.env.h.nodes.length =
      s.frame.env.h.nodes.length + (if p.expect.error.isSome then 0 else n) := by
  induction steps with
  | stop _ =>
    cases p.expect.error <;> exact ⟨rfl,rfl⟩
  | @more i s n t adv hit tail ih =>
    have old := hit.evaluated.length
    have count : (s.next p.body).errors.nodes.length =
        s.errors.nodes.length + (if p.expect.error.isSome then 1 else 0) := by
      unfold Snapshot.next
      rw [hit.exact]
      cases p.expect.error with
      | none => rfl
      | some k =>
        change (s.errors.nodes ++ [k.object]).length = s.errors.nodes.length+1
        rw [List.length_append];rfl
    have objects : (s.next p.body).frame.env.h.nodes.length =
        s.frame.env.h.nodes.length + (if p.expect.error.isSome then 0 else 1) := by
      rw [← hit.exact]
      generalize e : p.body = b at old ⊢
      cases b <;> exact old
    rw [ih.1,ih.2,count,objects]
    cases p.expect.error <;>
      simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte,Nat.add_zero,Nat.add_assoc,
        Nat.add_comm 1 n,and_self]

end JsProof.Test262.SmClassLoop
