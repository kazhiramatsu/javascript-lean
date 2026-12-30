import Test262StringReplacePlain
import Test262DynamicFunctionCreate
import Test262ArgumentsState

/-! Function constructor arguments are ordinary source strings.
Parameter and body parsing are separate. The host policy is a
distinct hypothesis, checked before parsing the body. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringReplaceConstruct
open Objects
open Values (Text Datum)
open StringScripts (World State operations)
open Objects.DynamicFunction (Source Action Prepared)
open JsProof.Test262.DynamicFunction (Host inner)

inductive Code where
  | empty
  | offset (n : Nat)
  deriving Lean.ToExpr, Repr

def spelling (n : Nat) := Assignments.ascii "return arguments[1]+" ++ NumberText.digits n ++ [59]

def compile (s : Source) : Option Code := do
  guard (decide (s.parameters = []))
  if s.body.isEmpty then return .empty
  let [.word "return",.word "arguments",.lb,.number 1,.rb,.plus,.number n,.semi] ←
    inner s.body | none
  guard (decide (n ≤ 65535 ∧ s.body = spelling n))
  return .offset n

inductive Compiled (s : Source) : Code → Prop where
  | empty : s.parameters = [] → s.body = [] → Compiled s .empty
  | offset : s.parameters = [] → s.body = spelling n → n ≤ 65535 →
      inner s.body = some [.word "return",.word "arguments",.lb,.number 1,.rb,
        .plus,.number n,.semi] → Compiled s (.offset n)

theorem compiled (ok : compile s = some c) : Compiled s c := by
  obtain ⟨_,guarded,rest⟩ := Assign.bind_some_iff.mp ok
  have params : s.parameters = [] := of_decide_eq_true (GeneratorMeta.guarded guarded)
  split at rest
  next empty =>
    cases rest
    exact .empty params (List.isEmpty_iff.mp empty)
  next =>
    obtain ⟨_,tokens,tail⟩ := Assign.bind_some_iff.mp rest
    split at tail
    next =>
      obtain ⟨_,safe,done⟩ := Assign.bind_some_iff.mp tail
      cases done
      obtain ⟨small,exactText⟩ := of_decide_eq_true (GeneratorMeta.guarded safe)
      exact .offset params exactText small tokens
    next => cases tail

def permit (s : Source) := decide (s.parameters = [] ∧ (s.body = [] ∨ s.body = spelling 42))

def permitted (s : Source) : Prop := s.parameters = [] ∧ (s.body = [] ∨ s.body = spelling 42)

theorem permit_iff : permit s = true ↔ permitted s := decide_eq_true_iff

def evaluate : Action World Unit Text Objects.Value :=
  fun h s => some (.ok (.primitive (.text s)),h)

def convert : Action World Unit Objects.Value Text := fun h v => do
  let (.normal s,t) ← Strings.toText operations h v | none
  return (.ok s,t)

def arguments : Option Text → List Text
  | none => []
  | some text => [text]

def source (host : Host) (h : World) (body : Option Text) : Option (Code × World) := do
  let (.ok s,t) ← Objects.DynamicFunction.prepare evaluate convert h (arguments body) | none
  guard (host s)
  return (← compile s,t)

def SourceOf (host : Host) (h : World) (body : Option Text) (c : Code) (t : World) :=
  ∃ s, Prepared evaluate convert h (arguments body) (.ok s,t) ∧ host s = true ∧ Compiled s c

theorem sourced (ok : source host h body = some (c,t)) : SourceOf host h body c t := by
  obtain ⟨⟨r,u⟩,prepare,rest⟩ := Assign.bind_some_iff.mp ok
  cases r with
  | abrupt => cases rest
  | ok s =>
    obtain ⟨_,pass,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,parse,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact ⟨s,Objects.DynamicFunction.prepare_iff.mp prepare,GeneratorMeta.guarded pass,compiled parse⟩

theorem denied (host : Host) (noneAllowed : ∀ s, host s = false) (h : World) (body : Option Text) :
    source host h body = none := by
  cases run : source host h body with
  | none => rfl
  | some result =>
    cases result
    obtain ⟨s,_,yes,_⟩ := sourced run
    rw [noneAllowed] at yes
    cases yes

end JsProof.Test262.StringReplaceConstruct
