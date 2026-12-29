import Test262GlobalConstructorSlots

/-! EvaluateNew evaluates the list first. Successful constructors
project the fresh result to a brand and script-relevant internal data.
The only argument that allocates a visible object is the empty array.
Only zero- and one-argument safe cases are admitted. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalConstructor
open Objects
open Values (Number)
open Constructors (Actual)
open Objects.Iteration

inductive Payload where
  | object
  | boolean (b : Bool)
  | number (n : Number)
  | date (ms : Nat)
  | regexp (pattern : RegExpCore.Pattern)
  | function (code : Test262.DynamicFunction.Code)
  | aggregate (errors : List Objects.Value)
  | block (shared : Bool) (bytes : List Nat)

def zeros (n : Nat) := List.replicate n (0 : Nat)

theorem zeroed (n : Nat) : (zeros n).length = n ∧ ∀ byte ∈ zeros n, byte = 0 := by
  refine ⟨List.length_replicate,?_⟩
  intro b mem
  exact (List.mem_replicate.mp mem).2

inductive Created : Kind → List Actual → Payload → Prop where
  | object : Created .object [] .object
  | boolean : Created .boolean [] (.boolean false)
  | number : Created .number [] (.number .posZero)
  | date : n ≤ 8640000000000000 →
      Created .date [.datum (.number (.ofNat n))] (.date n)
  | regexp : RegExpCore.compile false .empty = RegExpCore.epsilon →
      Created .regexp [.datum (.text [])] (.regexp .empty)
  | function : Test262.DynamicFunction.compile (Objects.DynamicFunction.separate []) =
      some (.function code) → Created .function [] (.function code)
  | aggregate : Indexed.Collected iterate arrayWorld [] t →
      Created .aggregate [.array addr []] (.aggregate [])
  | block {blockBytes : List Nat} : DataViews.toIndex (.ofNat n) = .ok n →
      blockBytes.length = n → (∀ byte ∈ blockBytes, byte = 0) →
      Created (.buffer shared) [.datum (.number (.ofNat n))] (.block shared blockBytes)
  | empty : Created (.buffer shared) [] (.block shared [])

def supported : Kind → Input → Bool
  | .functionOnly,_ => true
  | .object,.none | .boolean,.none | .number,.none | .function,.none
  | .aggregate,.array | .regexp,.text | .buffer _,.none => true
  | .date,.decimal n => decide (n ≤ 8640000000000000)
  | .buffer _,.decimal n => decide (n ≤ 4096)
  | _,_ => false

theorem body {k : Kind} {args : Input} (construct : k.constructible = true)
    (ok : supported k args = true) (start : Nat) :
    ∃ payload, Created k (args.values start) payload := by
  cases k <;> cases args <;> try contradiction
  · exact ⟨_,.object⟩
  · exact ⟨_,.number⟩
  · exact ⟨_,.boolean⟩
  · exact ⟨_,.date (of_decide_eq_true ok)⟩
  · exact ⟨_,.regexp empty_pattern⟩
  · exact ⟨_,.function empty_body⟩
  · obtain ⟨t,closed⟩ := no_errors
    exact ⟨_,.aggregate closed⟩
  · exact ⟨_,.empty⟩
  · rename_i shared n
    have safe : n ≤ 4096 := of_decide_eq_true ok
    exact ⟨_,.block (DataViews.index_natural (Nat.le_trans safe (by decide)))
        (zeroed n).1 (zeroed n).2⟩

def completion (k : Kind) (args : Input) (start : Nat) : Objects.Completion ObjectId :=
  if k.constructible then .normal (args.next start) else .typeError

inductive EvaluateNew (k : Kind) (args : Input) (start : Nat) :
    Objects.Completion ObjectId → Nat → Prop where
  | rejects : Constructors.Arguments start args.expressions actual next →
      k.constructible = false → EvaluateNew k args start .typeError next
  | constructs : Constructors.Arguments start args.expressions actual next →
      k.constructible = true → Created k actual payload →
      EvaluateNew k args start (.normal next) (next+1)

theorem run_new {k : Kind} {args : Input} (ok : supported k args = true) (n : Nat) :
    EvaluateNew k args n (completion k args n)
      (if k.constructible then args.next n + 1 else args.next n) := by
  cases flag : k.constructible with
  | false => rw [completion,flag]; exact .rejects (values args n) flag
  | true =>
    obtain ⟨_,built⟩ := body flag ok n
    rw [completion,flag]
    exact .constructs (values args n) flag built

theorem rejected_after_array (n : Nat) :
    EvaluateNew .functionOnly .array n .typeError (n+1) :=
  .rejects (values .array n) rfl

end JsProof.Test262.GlobalConstructor
