import ObjectTypedRangePrepare
import ObjectTypedSpecies

/-!
ECMA-262 2025 §§23.2.3.27 and 23.2.3.30. The two methods snapshot
length differently on an out-of-bounds receiver. Both convert the
arguments before SpeciesConstructor. Only an auto-length subarray
with undefined end omits the length argument.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Window
open Values

open Outcome (after Follows after_iff)
open ArraySearch (truncate)
open ArrayEdit (relative)
open Ranges (Ops endAt)
open Species (Arguments)

inductive Method where
  | slice | subarray
  deriving Repr, DecidableEq, Lean.ToExpr

structure Request where
  method : Method
  start : Value
  stop : Value
  deriving Repr, Lean.ToExpr

structure Span where
  first : Nat
  finish : Nat
  automatic : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

def Span.count (a : Span) := a.finish - a.first
def Span.fixed (a : Span) := if a.automatic then none else some a.count
def Span.offset (a : Span) (v : View) := v.offset+a.first*v.element.bytes

def Span.arguments (a : Span) (v : View) : Method → Arguments
  | .slice => .size a.count
  | .subarray => .region v.buffer (a.offset v) a.fixed

def snapshot (w : Witness) : Method → Option Nat
  | .slice => w.length
  | .subarray => some (w.length.getD 0)

def automatic (v : View) (q : Request) :=
  decide (q.method = .subarray ∧ v.fixed = none ∧ q.stop = .undef)

variable {S : Type}

def convert (ops : Ops S) (v : View) (q : Request) (n : Nat) (h : Heap S) :=
  after (ops.number h q.start) fun x t =>
    after (endAt ops n t q.stop) fun endIndex u =>
      some (Completion.normal (Span.mk (relative n (truncate x)) endIndex (automatic v q)),u)

def prepare (ops : Ops S) (w : Witness) (q : Request) (h : Heap S) : Option (Outcome S Span) :=
  match snapshot w q.method with
  | none => some (.typeError,h)
  | some n => convert ops w.view q n h

def Converted (ops : Ops S) (v : View) (q : Request) (n : Nat) (h : Heap S) :=
  Follows (fun out => ops.number h q.start = some out) fun x t =>
    Follows (fun out => endAt ops n t q.stop = some out) fun j u (out : Outcome S Span) =>
      out = (.normal ⟨relative n (truncate x),j,automatic v q⟩,u)

inductive Prepared (ops : Ops S) (w : Witness) (q : Request) (h : Heap S) :
    Outcome S Span → Prop where
  | invalid : snapshot w q.method = none → Prepared ops w q h (.typeError,h)
  | convert : snapshot w q.method = some n → Converted ops w.view q n h out →
      Prepared ops w q h out

variable {ops : Ops S} {q : Request} {w : Witness} {v : View} {n : Nat}
  {h t : Heap S} {out : Outcome S Span}

theorem converted_iff :
    convert ops v q n h = some out ↔ Converted ops v q n h out := by
  refine after_iff (fun _ => Iff.rfl) (fun _ _ => after_iff (fun _ => Iff.rfl) ?_)
  exact fun _ _ => ⟨fun e => (Option.some.inj e).symm,fun e => congrArg some e.symm⟩

theorem prepared_iff : prepare ops w q h = some out ↔ Prepared ops w q h out := by
  constructor
  · intro ok
    cases hit : snapshot w q.method with
    | none => rw [prepare,hit] at ok;cases ok;exact .invalid hit
    | some n => rw [prepare,hit] at ok;exact .convert hit (converted_iff.mp ok)
  · intro done
    cases done with
    | invalid gone => rw [prepare,gone]
    | convert len good => rw [prepare,len];exact converted_iff.mpr good

theorem invalid_slice (start stop : Value) (gone : w.length = none) :
    Prepared ops w ⟨.slice,start,stop⟩ h (.typeError,h) := .invalid gone

theorem invalid_subarray (gone : w.length = none) (sub : q.method = .subarray) :
    prepare ops w q h = convert ops w.view q 0 h := by
  rw [prepare,sub,snapshot,gone];rfl

theorem ordinary_length (m : Method) (size : w.length = some n) : snapshot w m = some n := by
  cases m <;> rw [snapshot,size] <;> rfl

end JsProof.Objects.TypedArrays.Window
