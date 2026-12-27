import Test262AsyncGeneratorGetterTask

/-!
Evaluate SameValue from the actual result and message fields. A failed assertion stops the remaining reads and rejects that callback. The bare assertion checks a Boolean. All message lookups use the Error object retained by the getter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorGetter
open Values

def Test.ok (t : Test) := (Async.Value.scalar t.actual).same (.scalar t.expected)

def passes : List Test → Bool
  | [] => true
  | t :: ts => t.ok && passes ts

def observed : List Test → List Test
  | [] => []
  | t :: ts => if t.ok then t :: observed ts else [t]

def Client.record (c : Client) (xs : List Test) : Client :=
  {c with observed := c.observed ++ AsyncGeneratorGetter.observed xs}

def assertions (ts : List Test) : Ops := (observed ts).map (fun t => Op.check t.ok)

def Client.failure (c : Client) (id : Nat) (ts : List Test) : Plan :=
  (c.record ts,assertions ts ++ [rejectWith id (.testError id)])

def Client.observe (c : Client) (id : Nat) (ts : List Test) : Plan :=
  let op := if passes ts then fulfil id Async.undef else rejectWith id (.testError id)
  (c.record ts,assertions ts ++ [op])

def Output.tests (result : Output) (expected : Expected) : List Test :=
  [⟨result.value,expected.value⟩,⟨.flag result.done,.flag expected.done⟩]

def Client.answer (c : Client) (r : Async.Outcome) : Option Output := do
  let result ← c.result
  guard (r = .fulfilled (object result.id))
  return result

def Client.checked (c : Client) (source : Poison) (id child : Nat) (expected : Text)
    (before after : List Test) : Option Plan := do
  if !passes before then return c.failure child before
  let (msg,h) ← inspect source.message c.heap id
  return Client.observe {c with heap := h} child (before ++ (⟨.text msg,.text expected⟩ :: after))

theorem Test.ok_iff (t : Test) : t.ok = true ↔ t.actual = t.expected := by
  rw [ok,Async.Value.same_iff,Async.Value.scalar.injEq]

theorem passes_iff (ts : List Test) :
    passes ts = true ↔ ∀ t ∈ ts, t.actual = t.expected := by
  induction ts with
  | nil => exact ⟨fun _ _ h => (by cases h),fun _ => rfl⟩
  | cons t ts ih =>
    rw [passes,Bool.and_eq_true,t.ok_iff,ih]
    constructor
    · rintro ⟨head,tail⟩ x hx
      cases hx with
      | head => exact head
      | tail _ h => exact tail _ h
    · intro ok
      exact ⟨ok t (.head _),fun y h => ok y (.tail _ h)⟩

theorem observed_all {ts : List Test} (ok : passes ts = true) : observed ts = ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [passes,Bool.and_eq_true] at ok
    rw [observed,ite_eq_left ok.1,ih ok.2]

end JsProof.Test262.AsyncGeneratorGetter
