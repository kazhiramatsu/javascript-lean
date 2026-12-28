import Test262TemplateValues
import Test262StringCoercion
import ObjectOutcomeTrace

/-!
Untagged TemplateLiteral evaluation, ECMA-262 (2025) §13.2.8.6.
The client evaluates an expression including GetValue. Conversion uses
ToPrimitive with the string hint before entering the next expression.
The heap type and expression grammar are parameters of these rules.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateExpressions
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects

open AnnexProperty (allowed)
namespace Flow

variable {A S : Type}
abbrev Eval (A S : Type) := A → Heap S → Option (Outcome S V)
abbrev Rules (A S : Type) := A → Heap S → Outcome S V → Prop

def cook (l : Literal A) : Bool := l.parts.all fun s => s.cooked.isSome

theorem valid_parts {l : Literal A} (ok : cook l = true) {s : Segment}
    (member : s ∈ l.parts) : ∃ tv, s.cooked = some tv := by
  unfold cook at ok
  generalize l.parts = all at *
  induction all with
  | nil => cases member
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    cases member with
    | head =>
      have hit := ok.1
      cases value : s.cooked with
      | none => rw [value] at hit; cases hit
      | some v => exact ⟨v,rfl⟩
    | tail _ h => exact ih ok.2 h

def hole (ops : Strings.Ops S) (run : Eval A S) (x : A) (h : Heap S) :=
  Outcome.after (run x h) fun v t => Strings.toText ops t v

def Hole (ops : Strings.Ops S) (E : Rules A S) (x : A) (h : Heap S) :=
  Outcome.Follows (E x h) fun v t => Strings.Coerced ops t v .string ops.codec.asText

section
variable {ops : Strings.Ops S} {run : Eval A S} {E : Rules A S}
  {x : A} {h t u : Heap S} {v e : V} {out : Outcome S Text}
  {acc tv : Text} {s : Segment} {rest : List (A × Segment)} {l : Literal A}

theorem hole_iff (exec : ∀ x h o, run x h = some o ↔ E x h o) :
    hole ops run x h = some out ↔ Hole ops E x h out :=
  Outcome.after_iff (exec x h) (fun _ _ => Strings.coerce_iff)

/-- The accumulated prefix is a UTF-16 string. Reject overlong partial
results rather than approximate a result or throw an invented exception. -/
def spans (ops : Strings.Ops S) (run : Eval A S) :
    List (A × Segment) → Text → Heap S → Option (Outcome S Text)
  | [],acc,h => some (.normal acc,h)
  | (x,s)::xs,acc,h => Outcome.after (hole ops run x h) fun middle t => do
    let tail ← s.cooked
    let next := acc ++ middle ++ tail
    guard (Strings.allowed next)
    spans ops run xs next t

end

inductive Steps (ops : Strings.Ops S) (E : Rules A S) :
    List (A × Segment) → Text → Heap S → Outcome S Text → Prop where
  | endText : Steps ops E [] acc h (.normal acc,h)
  | typeError : Hole ops E x h (.typeError,t) →
      Steps ops E ((x,s)::xs) acc h (.typeError,t)
  | thrown : Hole ops E x h (.throwValue e,t) →
      Steps ops E ((x,s)::xs) acc h (.throwValue e,t)
  | next : Hole ops E x h (.normal middle,t) → s.cooked = some tail →
      Text.Representable (acc ++ middle ++ tail) →
      Steps ops E xs (acc ++ middle ++ tail) t out →
      Steps ops E ((x,s)::xs) acc h out

variable {ops : Strings.Ops S} {run : Eval A S} {E : Rules A S}
  {x : A} {h t u : Heap S} {v e : V} {out : Outcome S Text}
  {acc tv : Text} {s : Segment} {rest : List (A × Segment)} {l : Literal A}

theorem steps_iff (exec : ∀ x h o, run x h = some o ↔ E x h o) :
    spans ops run rest acc h = some out ↔ Steps ops E rest acc h out := by
  constructor
  · intro ok
    induction rest generalizing acc h with
    | nil => cases ok; exact .endText
    | cons head xs ih =>
      obtain ⟨y,k⟩ := head
      rw [spans] at ok
      obtain ⟨⟨c,u⟩,one,rest⟩ := unpack ok
      have got := (hole_iff exec).mp one
      cases c with
      | typeError => cases rest; exact .typeError got
      | throwValue => cases rest; exact .thrown got
      | normal m =>
        obtain ⟨tail,tv,rest⟩ := unpack rest
        obtain ⟨_,safe,rest⟩ := unpack rest
        exact .next got tv (Strings.allowed_iff.mp (allowed safe)) (ih rest)
  · intro ok
    induction ok with
    | endText => rfl
    | typeError got | thrown got => rw [spans,(hole_iff exec).mpr got]; rfl
    | next got tv safe _ ih =>
      rw [spans,(hole_iff exec).mpr got]
      dsimp only [Outcome.after,Bind.bind,Option.bind,Outcome.bind]
      rw [tv]
      dsimp only [Bind.bind,Option.bind]
      rw [Strings.allowed_iff.mpr safe]
      exact ih

theorem expression_throws (bad : run x h = some (.throwValue e,t)) :
    spans ops run ((x,s)::rest) acc h = some (.throwValue e,t) := by
  rw [spans,hole,bad]; rfl

theorem conversion_throws (ok : run x h = some (.normal v,t))
    (bad : Strings.toText ops t v = some (.throwValue e,u)) :
    spans ops run ((x,s)::rest) acc h = some (.throwValue e,u) := by
  rw [spans,hole,ok]
  exact Outcome.abort bad _

def evaluate (ops : Strings.Ops S) (run : Eval A S) (l : Literal A) (h : Heap S) := do
  guard (cook l)
  let first ← l.first.cooked
  guard (Strings.allowed first)
  spans ops run l.rest first h

def Evaluates (ops : Strings.Ops S) (E : Rules A S) (l : Literal A)
    (h : Heap S) (out : Outcome S Text) : Prop :=
  cook l = true ∧ ∃ first, l.first.cooked = some first ∧ Text.Representable first ∧
    Steps ops E l.rest first h out

theorem evaluate_iff (exec : ∀ x h o, run x h = some o ↔ E x h o) :
    evaluate ops run l h = some out ↔ Evaluates ops E l h out := by
  constructor
  · intro ok
    obtain ⟨_,good,ok⟩ := unpack ok
    obtain ⟨first,head,ok⟩ := unpack ok
    obtain ⟨_,safe,ok⟩ := unpack ok
    exact ⟨allowed good,first,head,Strings.allowed_iff.mp (allowed safe),(steps_iff exec).mp ok⟩
  · rintro ⟨good,first,head,safe,steps⟩
    rw [evaluate,good]
    change (l.first.cooked.bind _) = _
    rw [head]
    dsimp only [Option.bind]
    rw [Strings.allowed_iff.mpr safe]
    exact (steps_iff exec).mpr steps

end Flow

end JsProof.Test262.TemplateExpressions
