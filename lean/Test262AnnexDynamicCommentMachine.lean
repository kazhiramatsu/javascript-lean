import ObjectDynamicComment
import Test262DynamicFunctionCreate

/-! The only admitted non-throwing source has no tokens in either
part. Its compilation and ordinary function installation are inherited
from the dynamic-function machine. Host denial and unsupported grammar
are separate from a syntax failure. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.AnnexDynamicComment
open Objects.DynamicComment
open Objects.DynamicFunction (Source Prepared)
open DynamicFunction (Argument Trace Host allow Creation Code)
open Values (Text)

def initial : Trace := ⟨[],[]⟩
def argument (s : Text) : Argument := ⟨.constant (.primitive (.literal (.text s))),[]⟩
def empty : Code := ⟨[],.implicit⟩

def forms (src : Source) : Option Field := do
  guard (decide (src.parameters.length + src.body.length + 32 ≤ 9007199254740991))
  let f ← scan false src.parameters
  let .empty ← scan false (bodyText src) | none
  match f with
  | .decrement => return .decrement
  | .empty =>
    let .empty ← scan false (src.parameters ++ [10]) | none
    return .empty

def installed := DynamicFunction.finish allow .call ⟨[],[]⟩

theorem ordinary : installed = some (.created empty) :=
  DynamicFunction.installed_function rfl

def finish (host : Host) (src : Source) : Option Creation := do
  if !host src then return .denied
  match ← forms src with
  | .empty => installed
  | .decrement => return .syntaxError

theorem denied {host : Host} {src : Source} (h : host src = false) :
    finish host src = some .denied := by
  rw [finish,h]
  rfl

abbrev Fits (src : Source) :=
  src.parameters.length + src.body.length + 32 ≤ 9007199254740991

inductive Parsed : Source → Field → Prop where
  | legal : Fits src → EmptyFunction src → Parsed src .empty
  | syntaxError : Fits src → Parses false src.parameters .decrement →
      Parses false (bodyText src) .empty → Parsed src .decrement

theorem forms_iff {src : Source} {f : Field} : forms src = some f ↔ Parsed src f := by
  unfold forms
  constructor
  · intro h
    obtain ⟨_,small,rest⟩ := Objects.Assign.bind_some_iff.mp h
    have fits : Fits src := by
      unfold guard at small
      split at small
      next yes => exact of_decide_eq_true yes
      next => cases small
    obtain ⟨a,p,rest⟩ := Objects.Assign.bind_some_iff.mp rest
    obtain ⟨b,q,rest⟩ := Objects.Assign.bind_some_iff.mp rest
    cases b with
    | decrement => cases rest
    | empty =>
      cases a with
      | decrement =>
        cases rest
        exact .syntaxError fits (scan_iff.mp p) (scan_iff.mp q)
      | empty =>
        obtain ⟨z,zok,done⟩ := Objects.Assign.bind_some_iff.mp rest
        cases z with
        | decrement => cases done
        | empty =>
          cases done
          exact .legal fits ⟨scan_iff.mp p,scan_iff.mp q,scan_iff.mp zok⟩
  · intro parsed
    cases parsed with
    | legal fits clean =>
      rw [decide_eq_true fits,scan_iff.mpr clean.1,scan_iff.mpr clean.2.1,scan_iff.mpr clean.2.2]
      rfl
    | syntaxError fits p q =>
      rw [decide_eq_true fits,scan_iff.mpr p,scan_iff.mpr q]
      rfl

def event : Field → Creation
  | .empty => .created empty
  | .decrement => .syntaxError

theorem completion {src : Source} {host : Host} (enabled : host src = true)
    {f : Field} (parse : Parsed src f) : finish host src = some (event f) := by
  rw [finish,enabled,forms_iff.mpr parse]
  cases f with
  | empty => exact ordinary
  | decrement => rfl

def evaluate (args : List Text) : Option Field := do
  let (.ok src,_) ← DynamicFunction.converted initial (args.map argument) | none
  forms src

def Ready (args : List Text) (f : Field) :=
  ∃ src t, Prepared DynamicFunction.argument DynamicFunction.toText initial
    (args.map argument) (.ok src,t) ∧ Parsed src f

theorem evaluate_iff {args : List Text} {f : Field} :
    evaluate args = some f ↔ Ready args f := by
  constructor
  · intro h
    obtain ⟨⟨v,t⟩,conv,done⟩ := Objects.Assign.bind_some_iff.mp h
    cases v with
    | abrupt => cases done
    | ok src => exact ⟨src,t,DynamicFunction.converted_iff.mp conv,forms_iff.mp done⟩
  · rintro ⟨src,t,conv,done⟩
    rw [evaluate,DynamicFunction.converted_iff.mpr conv]
    exact forms_iff.mpr done

theorem Ready.call {args : List Text} {f : Field} (ok : Ready args f) :
    ∃ src t, DynamicFunction.converted initial (args.map argument) = some (.ok src,t) ∧
      finish allow src = some (event f) := by
  obtain ⟨src,t,conv,parsed⟩ := ok
  exact ⟨src,t,DynamicFunction.converted_iff.mpr conv,completion rfl parsed⟩

end JsProof.Test262.AnnexDynamicComment
