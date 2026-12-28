import Test262TemporalOffsetLoop
import ObjectTemporalOptionOrder

/-!
A call with a closed option bag. A roundTo string is shorthand for a
fresh null-prototype bag. A user literal has the ordinary prototype.
Both use actual decoded code units, including NUL and non-ASCII units.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalOptions
open Objects Objects.Temporal
open Objects.Temporal.Options (Field Kind Step Group First Decision)
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open Values (Text)

abbrev Tokens := TemporalLex.Tokens

inductive Style where
  | literal | microseconds | shorthand
  deriving Repr, DecidableEq, Lean.ToExpr

structure Request where
  key : Options.Field
  style : Style
  deriving Repr, Lean.ToExpr

def Request.lookup (r : Request) (x : Text) (f : Options.Field) : Option Text :=
  if f = r.key then some x
  else if r.style = .microseconds ∧ f = .smallestUnit then some (Options.ascii "microsecond")
  else none

def Request.usable (r : Request) (k : Options.Kind) : Bool :=
  match r.style with
  | .literal => true
  | .microseconds => decide (r.key = .roundingMode)
  | .shorthand => decide (r.key = .smallestUnit ∧ k = .round)

inductive ValuesSource where
  | once (x : Text)
  | array (xs : List Text)
  deriving Repr, Lean.ToExpr

structure Program where
  first : Fixture
  second : Option Fixture
  receiverFirst : Bool
  op : TemporalInvalid.Op
  request : Request
  source : ValuesSource
  deriving Repr, Lean.ToExpr

def Program.site (p : Program) : Site := ⟨p.first.input.family,p.op⟩

def method : TemporalInvalid.Op → Option Options.Kind
  | .since | .until => some .difference
  | .round => some .round
  | .total => some .total
  | .stringify => some .display
  | _ => none

def Program.kind (p : Program) : Options.Kind := (method p.op).getD .display

def Program.order (p : Program) : List Options.Step :=
  (Options.readOrder p.kind p.site.family).getD []

def Program.auxiliary (p : Program) : Bool :=
  if p.kind = .difference then TemporalInvalid.initialized p.site.family p.second
  else p.second.isNone && p.receiverFirst

def error (p : Program) (x : Text) : Option Options.Step :=
  Options.errorAt p.kind (p.request.lookup x) p.order

def rejected (p : Program) (x : Text) :=
  match error p x with
  | some s => decide (s.field = p.request.key)
  | none => false

def values (p : Program) : Bool :=
  match p.source with
  | .once x => rejected p x
  | .array xs => decide (xs.length ≤ Arrays.maxLength) && !xs.isEmpty && xs.all (rejected p)

def check (p : Program) : Bool :=
  p.site.target.admitted && p.site.op.proto &&
  decide (method p.op = some p.kind) &&
  decide (Options.readOrder p.kind p.site.family = some p.order) &&
  p.request.usable p.kind &&
  TemporalInvalid.appropriate p.site.family p.first.input && p.auxiliary && values p

def CheckedValues (p : Program) : ValuesSource → Prop
  | .once x => rejected p x = true
  | .array xs => xs.length ≤ Arrays.maxLength ∧ xs.isEmpty = false ∧ xs.all (rejected p) = true

structure Checked (p : Program) : Prop where
  listed : p.site.target.Listed
  prototype : p.site.op.proto = true
  selected : method p.op = some p.kind
  order : Options.readOrder p.kind p.site.family = some p.order
  style : p.request.usable p.kind = true
  input : TemporalInvalid.appropriate p.site.family p.first.input = true
  aux : p.auxiliary = true
  data : CheckedValues p p.source

theorem checked {p : Program} (ok : check p = true) : Checked p := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨listed,proto⟩,op⟩,order⟩,style⟩,input⟩,aux⟩,data⟩ := ok
  refine ⟨TemporalBuiltin.listed listed,proto,op,order,style,input,aux,?_⟩
  unfold values at data
  cases e : p.source with
  | once x => rw [e] at data; exact data
  | array xs =>
    simp only [e,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at data
    exact ⟨data.1.1,data.1.2,data.2⟩

theorem failed {p : Program} {x} (ok : rejected p x = true) :
    ∃ s, s.field = p.request.key ∧ Options.First p.kind (p.request.lookup x) p.order s := by
  unfold rejected at ok
  split at ok
  · next s e => exact ⟨s,of_decide_eq_true ok,Options.first_error.mp e⟩
  · cases ok

end JsProof.Test262.TemporalOptions
