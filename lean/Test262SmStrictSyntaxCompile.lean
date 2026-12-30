import Test262SmStrictSyntaxObserve
import Test262SmStrictSyntaxTarget
import Test262DirectivePrologue

/-!
Generation of an ordinary Function with no parameters. Its FunctionBody gets a leading and a trailing line feed. It is never invoked. The caller's strictness cannot leak into that code.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictSyntax
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

abbrev Shape (α : Type) := Bool → Tokens → Option α

def flag (localMode : Bool) := if localMode then
  [Directive.Item.literal (ascii "use strict") true, .other] else [.other]

def mode (parent own : Bool) := Directive.effective parent (flag own)

theorem strict_iff {parent own} :
    mode parent own = true ↔ parent = true ∨ own = true := by
  cases parent <;> cases own <;> decide

def prologue (ts : Tokens) : Bool × Tokens :=
  match take [SmGeneratorSyntax.directive,.semi] ts with
  | none => (false,ts)
  | some more => (true,more)

def block (s : Text) := 10::(s++[10])

def identity : DynamicFunction.Action Unit Unit Text Text := fun _ x => some (.ok x,())

theorem prepared (s : Text) :
    DynamicFunction.Prepared identity identity () [s] (.ok ⟨[],s⟩,()) :=
  DynamicFunction.prepare_iff.mp rfl

variable {α : Type}

def analyze (reader : Shape α) (input : Text) : Option α := do
  let (own,ts) := prologue (← tokens input)
  reader (mode false own) ts

def Decoded (reader : Shape α) (input : Text) (a : α) :=
  ∃ ts, Spelled input ts ∧ tokens input = some ts ∧
    reader (mode false (prologue ts).1) (prologue ts).2 = some a

theorem decoded_iff {input : Text} {reader : Shape α} {a : α} :
    analyze reader input = some a ↔ Decoded reader input a := by
  unfold analyze
  constructor
  · intro h
    obtain ⟨ts,lex,formed⟩ := unpack h
    exact ⟨ts,spelled lex,lex,formed⟩
  · rintro ⟨ts,_,lex,formed⟩
    rw [lex]
    exact formed

def compiled (reader : Shape α) (illegal : α → Bool) : Oracle := fun r => do
  guard (!r.test.evaluates)
  let a ← analyze reader (block r.code)
  pure (illegal a == r.test.detects)

def Recognized (reader : Shape α) (legal : α → Prop) (r : Request) : Prop :=
  r.test.evaluates = false ∧
  DynamicFunction.Prepared identity identity () [r.code] (.ok ⟨[],r.code⟩,()) ∧
  ∃ a, Decoded reader (block r.code) a ∧ (legal a ↔ r.test.detects = false)

theorem bool_iff {a b : Bool} : some (a == b) = some true ↔ a = b := by
  cases a <;> cases b <;> decide

theorem recognized_iff {reader : Shape α} {illegal : α → Bool} {legal : α → Prop}
    (safety : ∀ a, illegal a = false ↔ legal a) (r : Request) :
    compiled reader illegal r = some true ↔ Recognized reader legal r := by
  constructor
  · intro yes
    obtain ⟨_,ok,more⟩ := unpack yes
    obtain ⟨a,read,last⟩ := unpack more
    have cmp : illegal a = r.test.detects := bool_iff.mp last
    exact ⟨(Bool.not_eq_true' _).mp (guarded ok),prepared _,a,decoded_iff.mp read,by rw [← safety a,cmp]⟩
  · rintro ⟨gate,_,a,body,iff⟩
    rw [← safety a] at iff
    have eq : illegal a = r.test.detects := by
      cases h : illegal a <;> cases k : r.test.detects <;> rw [h,k] at iff <;> first
      | rfl | exact Bool.noConfusion (iff.mp rfl) | exact Bool.noConfusion (iff.mpr rfl)
    exact GeneratorMeta.repack
      (show guard ((!r.test.evaluates) = true) = some () from by rw [gate];rfl)
      (GeneratorMeta.repack (decoded_iff.mpr body)
        (bool_iff.mpr eq))

end JsProof.Test262.SmStrictSyntax
