import Test262TypedFillCoerceRead
import Test262BigIntConversionCast

/-!
Distinguish SyntaxError from TypeError under ToBigInt. The isolated
heap binds slot zero to the current SyntaxError prototype. A parse
failure allocates a fresh error inheriting from that slot. Only the
class and identity of the exception are observable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFillCoerce
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout target targetId)
open KeyedTable.Read (Reader take text datum)
open ByteConversions (Column atIndex)
open Assignments (ascii)
open TypedCallback.Read (family binding same finish)
open TypedSetStore (Hooks State Memory)
open TypedSetOffset (Arg Trace argument)
open TypedSetGate (isBig)
open TypedArrays.Ranges (Request Plan Ops Runs prepare)

inductive Result where
  | normal (value : Datum)
  | wrongType
  | invalidSyntax
  deriving Repr, Lean.ToExpr

def cast (k : Family) (x : Datum) : Option Result := do
  if isBig k then
    match ← BigIntConversion.toBigInt (.primitive x) with
    | .value n => return .normal (.big n)
    | .typeError => return .wrongType
    | .syntaxError => return .invalidSyntax
    | _ => none
  else
    match ← TypedArrayWrite.scalar false x with
    | .normal y => return .normal y
    | .typeError => return .wrongType
    | _ => none

theorem invalid_iff (s : Text) :
    cast .big (.text s) = some .invalidSyntax ↔ ∀ n, ¬BigIntText.Literal s n := by
  rw [← BigIntConversion.string_error]
  unfold cast
  cases v : BigIntConversion.toBigInt (.primitive (.text s)) with
  | none => exact ⟨(by intro h;cases h),(by intro h;cases h)⟩
  | some result => cases result <;> constructor <;> intro h <;> first | rfl | cases h

theorem actualBigInt (x : Datum) {z : Int}
    (ok : cast .big x = some (.normal (.big z))) :
    BigIntConversion.Converted (.primitive x) (.value z) := by
  apply BigIntConversion.conversion_iff.mp
  unfold cast at ok
  cases v : BigIntConversion.toBigInt (.primitive x) with
  | none => rw [v] at ok;cases ok
  | some result => rw [v] at ok;cases result <;> cases ok <;> rfl

abbrev HeapState := State Trace
abbrev Local := Memory Trace

def raised (h : Local) : Outcome HeapState α :=
  let (id,t) := h.allocate {prototype:=some 0}
  (.throwValue (.object id),t)

def scalar (k : Family) (x : Datum) (h : Local) : Option (Outcome HeapState Datum) := do
  match ← cast k x with
  | .normal d => return (.normal d,h)
  | .wrongType => return (.typeError,h)
  | .invalidSyntax => return raised h

def machine (k : Family) (x : Arg) (size : Option Nat) : Ops HeapState where
  check _ := size
  number := x.hooks.numberOf
  scalar h v := Outcome.after (x.hooks.raw h v) (scalar k)

def request (x : Arg) : Request := .fill x.value .undef .undef

def outcome (t : Local) : Result → Outcome HeapState Plan
  | .normal d => (.normal (.fill d 0 1),t)
  | .wrongType => (.typeError,t)
  | .invalidSyntax => raised t

theorem opened {k : Family} {x : Arg} {r : Result}
    (ok : cast k x.primitive = some r) :
    Runs (machine k x (some 1)) (x.heap {}) (request x) (outcome (x.heap {} x.calls) r) := by
  apply TypedArrays.Ranges.runs_iff.mp
  rw [prepare,machine,request]
  change Outcome.after (Outcome.after (x.hooks.raw (x.heap {}) x.value) (scalar k))
    (fun v t => TypedArrays.Ranges.interval (machine k x (some 1)) 1 t .undef .undef
      (fun a b h => TypedArrays.Ranges.checked (machine k x (some 1)) h
        (fun n => .fill v a (min b n)))) = _
  rw [TypedSetOffset.primitive]
  change Outcome.after (scalar k x.primitive (x.heap {} x.calls)) _ = _
  rw [scalar,ok]
  cases r <;> rfl

theorem syntax_fresh (h : Local) :
    let out := raised (α:=Plan) h
    out.1 = .throwValue (.object h.nodes.length) ∧
    out.2.node h.nodes.length = some {prototype:=some 0} ∧
    out.2.extra = h.extra := by
  exact ⟨rfl,Heap.node_allocate h _,rfl⟩
end JsProof.Test262.TypedFillCoerce
