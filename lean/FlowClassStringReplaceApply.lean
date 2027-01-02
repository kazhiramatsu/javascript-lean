import FlowClassStringReplaceExpansion
import FlowClassStringProtocolRun
import ObjectStringReplacePath

/-! Functional replacement passes the match, exact UTF-16 position
    and original string. Only a normal callback return passes through
    ToString. Final heaps are explicit on every completion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.CallReplacement
open Objects
open Objects.Strings.Replacement (Mode)
open Values (Text)
open Linear (effect sequence machine effect_of_implements)
open ObjectEffect (next chain)
open TextReplacement (findAll indices)
variable {S : Type} {m : Coercion.Methods S Empty Empty} {ops : Strings.Ops S}

abbrev Program (S : Type) := Linear.Code (Heap S) (Strings.Functional.Trace S)

def pair (x : Strings.Functional.Trace S) := (x,x.heap)

def finish (status : Objects.Completion Text) (positions : List Nat) : Program S :=
  .read fun h => .done ⟨status,h,positions⟩

theorem exact_run {p : Program S} {h t : Heap S} {out} {y : Option (Strings.Functional.Trace S)}
    (eq : effect p h = y.map pair) :
    Runs machine p h out t ↔ y = some out ∧ out.heap = t := by
  rw [Linear.runs_iff,eq]
  cases y with
  | none => exact ⟨fun no => (by cases no),fun no => (by cases no.1)⟩
  | some r =>
    constructor
    · intro hit; cases hit; exact ⟨rfl,rfl⟩
    rintro ⟨eq,rfl⟩; cases eq; rfl

def invoke (m : Coercion.Methods S Empty Empty) (ops : Strings.Ops S)
    (j : Strings.Functional.Job) (i : Nat) : ObjectEffect.Code S Empty Empty Text :=
  next (m.call j.fn .undef (j.args i)) (PatternActions.text m ops)

theorem invokes (ok : Coercion.Models machine m ops.conversion) (j i) :
    Effect.Implements machine (invoke m ops j i) (fun h => Strings.Functional.applyAt ops j h i) :=
  chain (ok.call _ _ _) (g := fun v h => Strings.toText ops h v)
    (PatternActions.text_iff (ops := ops) ok)

def walk (m : Coercion.Methods S Empty Empty) (ops : Strings.Ops S)
    (j : Strings.Functional.Job) (pre : Text) (cursor : Nat) : List Nat → Program S
  | [] =>
    let last := pre ++ j.subject.drop cursor
    if Strings.allowed last then finish (.normal last) []
    else .blocked "oversized result"
  | i::rest => (invoke m ops j i).bind fun
    | .typeError => finish .typeError [i]
    | .throwValue e => finish (.throwValue e) [i]
    | .normal text =>
      let acc := j.add pre cursor i text
      if Strings.allowed acc then
        (walk m ops j acc (i+j.search.length) rest).bind fun out => .done (out.record i)
      else .blocked "oversized prefix"

theorem walk_effect (ok : Coercion.Models machine m ops.conversion) (j pre cursor is h) :
    effect (walk m ops j pre cursor is) h =
      (Strings.Functional.build ops j h pre cursor is).map pair := by
  induction is generalizing h pre cursor with
  | nil =>
    rw [walk,Strings.Functional.build]
    dsimp only
    cases Strings.allowed (pre ++ j.subject.drop cursor) <;> rfl
  | cons i rest ih =>
    rw [walk,sequence,effect_of_implements (invokes ok j i),Strings.Functional.build]
    cases Strings.Functional.applyAt ops j h i with
    | none => rfl
    | some p =>
      rcases p with ⟨(v|_|_),t⟩ <;> try rfl
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases Strings.allowed (j.add pre cursor i v) with
      | false => rfl
      | true =>
        rw [ite_eq_left rfl,ite_eq_left rfl,sequence,ih]
        cases Strings.Functional.build ops j t (j.add pre cursor i v) (i+j.search.length) rest <;> rfl

end JsProof.Flow.CallReplacement
