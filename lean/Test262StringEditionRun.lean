import Test262StringEditionFallback

/-! Both readings start from the same initialized realm and the
same first invocation. ES2025 aborts on the first GetV. The later
edition executes every invocation including a second split call.
Only the prototype, bindings and hook can be observed after a call.
Temporary arrays and iterators are projected to their observed data. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringEdition
open Objects
open Values (Text)
open StringScripts (World)

structure Test where
  call : Call
  expected : Observation
  deriving Repr, Lean.ToExpr

structure Program where
  setup : Setup
  first : Test
  remaining : List Test
  deriving Repr, Lean.ToExpr

def consistent (p : Setup) (x : Test) :=
  compatible p x.call &&
    match StringReplace.convert x.call.pattern with
    | none => false
    | some q => decide (observe x.call q = some x.expected)

def Later (p : Setup) (h : World) (x : Test) : Prop :=
  Listed x.call.method ∧
  Strings.Protocol.Executed .tc39_3009 (ops p) x.call.input h (.normal none,h) ∧
  ∃ q, StringScripts.codec.asText (.primitive x.call.pattern) = some (.normal q) ∧
    Text.Representable q ∧ Observed x.call q x.expected

theorem consistent_later (h : World) (ok : consistent p x = true) :
    compatible p x.call = true ∧ Later p h x := by
  obtain ⟨ready,ok⟩ := (Bool.and_eq_true ..).mp ok
  cases rendered : StringReplace.convert x.call.pattern with
  | none => rw [rendered] at ok;cases ok
  | some q =>
    rw [rendered] at ok
    obtain ⟨text,valid⟩ := StringReplace.converted rendered
    exact ⟨ready,listed _,skip _ _ _,q,text,valid,observed (of_decide_eq_true ok)⟩

inductive Completed (p : Setup) (h : World) : List Test → Nat → Prop where
  | done : Completed p h [] 0
  | next : Later p h x → Completed p h rest n → Completed p h (x :: rest) (n+1)

theorem all_later (h : World) (ok : List.all xs (consistent p) = true) :
    Completed p h xs xs.length := by
  induction xs with
  | nil => exact .done
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .next (consistent_later h ok.1).2 (ih ok.2)

theorem Completed.count (known : Completed p h xs n) : n = xs.length := by
  induction known with
  | done => rfl
  | next _ _ ih => exact congrArg Nat.succ ih

def check (p : Program) :=
  (prepare p.setup).isSome && consistent p.setup p.first && p.remaining.all (consistent p.setup)

def Verified (p : Program) : Prop :=
  ∃ h, Installed p.setup h ∧ Own p.setup h ∧ Different p.setup h p.first.call ∧
    Completed p.setup h (p.first :: p.remaining) (p.remaining.length + 1)

theorem verified (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨someHeap,first⟩,rest⟩ := ok
  cases made : prepare p.setup with
  | none => rw [made] at someHeap;cases someHeap
  | some h =>
    obtain ⟨installed,own⟩ := prepared made
    obtain ⟨same,later⟩ := consistent_later h first
    exact ⟨h,installed,own,different own same,.next later (all_later h rest)⟩

end JsProof.Test262.StringEdition
