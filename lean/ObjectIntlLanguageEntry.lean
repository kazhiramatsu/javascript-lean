import ObjectIntlLocaleList
import ObjectIntlInstance

/-!
ECMA-402 §15.1.1. Abrupt constructor paths after allocation.
The argument kind test happens before ToString. CoerceOptionsToObject
precedes the tag's syntax check. Unsupported objects or coercions leave
the relation open. They cannot justify a type or range exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleEntry
open Locales (text excluded Invalid Error)
open Values (Text)

inductive Request where
  | omitted
  | tag (v : Value)
  | nullOptions (s : Text)
  deriving Repr, Lean.ToExpr

def Request.args : Request → List Value
  | .omitted => []
  | .tag v => [v]
  | .nullOptions s => [text s,.primitive .null]

def Request.subject (r : Request) := r.args.headD .undef

def Request.options : Request → Value
  | .nullOptions _ => .primitive .null
  | _ => .undef

variable {S : Type}
def prepare (ops : ArraySearch.Ops S) (h : Heap S) (options : Value) : Option (Outcome S ObjectId) :=
  match options with
  | .primitive .undef =>
    let (id,t) := h.allocate {}
    some (Completion.normal id,t)
  | other => ArraySearch.toObject ops h other

/-- RangeError objects are fresh in the invocation realm. TypeError is
the distinguished primitive abrupt result used by the object model. -/
def range (proto : ObjectId) (h : Heap S) : Outcome S Value :=
  (.throwValue (.object h.nodes.length),(h.allocate {prototype:=some proto}).2)

def run (ops : ArraySearch.Ops S) (codec : Strings.Codec) (r : Request)
    (h : Heap S) (proto : ObjectId)
    (resume : Text → ObjectId → Heap S → Option (Outcome S Value)) :
    Option (Outcome S Value) := do
  if excluded r.subject then return (.typeError,h)
  let .primitive (.text _) := r.subject | none
  let .normal tag ← codec.asText r.subject | none
  let bag ← prepare ops h r.options
  bag.bind fun i t =>
    if Language.rejected tag then some (range proto t)
    else resume tag i t

def TypeFailure (r : Request) : Prop :=
  ∀ {S : Type} (ops : ArraySearch.Ops S) codec (h : Heap S) proto resume,
    run ops codec r h proto resume = some (.typeError,h)

theorem wrong {r} (bad : excluded (Request.subject r) = true) : TypeFailure r := by
  intro S ops codec h proto resume
  rw [run,bad]
  rfl

theorem null {s} (valid : Strings.allowed s = true) : TypeFailure (.nullOptions s) := by
  intro S ops codec h proto resume
  have rendered : codec.asText (text s) = some (.normal s) := by
    change (if Strings.allowed s then some (Completion.normal s) else none) = _
    rw [valid]; rfl
  rw [run]
  dsimp only [Request.subject, Request.args,List.headD]
  rw [rendered]; rfl

structure RangeFailure (s : Text) : Prop where
  invalid : Invalid s
  abrupt : ∀ {S : Type} (ops : ArraySearch.Ops S) codec (h : Heap S) proto resume,
    run ops codec (.tag (text s)) h proto resume = some (range proto (h.allocate {}).2)
  freshOptions : ∀ {S : Type} (h : Heap S), h.node h.nodes.length = none
  freshRange : ∀ {S : Type} (h : Heap S),
    (h.allocate {}).2.node (h.allocate {}).2.nodes.length = none

theorem rejected {s} (bad : Locales.malformed s = true) : RangeFailure s := by
  have invalid := Locales.invalid bad
  have failed := (Bool.and_eq_true _ _ |>.mp bad).2
  refine ⟨invalid,?_,fun h => Heap.allocate_fresh h {},fun h => Heap.allocate_fresh _ {}⟩
  intro S ops codec h proto resume
  rw [run]
  dsimp only [Request.subject, Request.args, List.headD]
  rw [invalid.render codec]
  dsimp only [Bind.bind, Option.bind, Request.options,prepare,Outcome.bind]
  rw [failed]; rfl

end JsProof.Objects.Intl.LocaleEntry
