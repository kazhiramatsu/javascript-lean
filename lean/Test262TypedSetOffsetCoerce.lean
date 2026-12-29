import Test262TypedSetOffsetArgument

/-!
Number-hint ToPrimitive through the existing exotic and ordinary
lookup operations. Conversion calls log in reverse order. For [] and
singleton arrays the builtin tag returns the ordinary join string
under unmodified Array.prototype, with no observable calls on elements.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetOffset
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

abbrev Trace := List Nat

def Arg.primitive : Arg → Datum
  | .scalar d | .plain (some d) _ | .plain none (some d) => d
  | .plain none none => .text (ascii "[object Object]")
  | .array none => .text []
  | .array (some b) => .text (ascii (if b then "1" else "0"))

def Arg.answer (x : Arg) (fn : Nat) : Option V :=
  match fn,x with
  | 3,_ => some (.object 1)
  | 4,_ => some (str "[object Object]")
  | 5,.plain (some d) _ | 6,.plain _ (some d) => some (.primitive d)
  | 8,.array _ => some (.primitive x.primitive)
  | _,_ => none

def Arg.hooks (x : Arg) : Hooks Trace where
  callable v := decide (v = .object 3 ∨ v = .object 4 ∨ v = .object 5 ∨
                        v = .object 6 ∨ v = .object 8)
  call fn self args h :=
    if self = .object 1 ∧ args = [] then
      match x.answer fn with
      | some result => (.normal result,{h with extra:={h.extra with data:=fn :: h.extra.data}})
      | none => (.typeError,h)
    else (.typeError,h)

def Arg.heap (x : Arg) (src : Object) (events : Trace := []) : Memory Trace :=
  ⟨[src,x.object,objectPrototype,{},{},{},{},arrayPrototype,{}],{data:=events}⟩

theorem primitive (x : Arg) (src : Object) :
    x.hooks.raw (x.heap src) x.value = some (.normal x.primitive,x.heap src x.calls) := by
  cases x with
  | scalar _ => rfl
  | plain a b => cases a <;> cases b <;> rfl
  | array a => cases a <;> rfl

theorem converted (x : Arg) (src : Object) :
    ∃ out, Conversion.Exotic.Converts x.hooks.coerce Symbols.Constant.toPrimitive.id
      (x.heap src) (some .number) x.value out ∧
      TypedPrimitive.datum out = some (.normal x.primitive,x.heap src x.calls) :=
  TypedPrimitive.raw_iff.mp (primitive x src)

def Arg.numeric (x : Arg) : Option Number := do
  let .normal (.number d) ← TypedArrayWrite.scalar false x.primitive | none
  return d

theorem converted_number {x : Arg} {d : Number} (ok : x.numeric = some d) (src : Object) :
    x.hooks.numberOf (x.heap src) x.value = some (.normal d,x.heap src x.calls) := by
  rw [Hooks.numberOf,primitive]
  change TypedSetStore.asNumber x.primitive _ = _
  unfold Arg.numeric at ok
  unfold TypedSetStore.asNumber
  cases v : TypedArrayWrite.scalar false x.primitive with
  | none => rw [v] at ok;cases ok
  | some c =>
    rw [v] at ok
    cases c with
    | normal t => cases t <;> cases ok <;> rfl
    | _ => cases ok

def Arg.index (x : Arg) : Option Nat := do
  let d ← x.numeric
  let .natural n := ArraySearch.truncate d | none
  return n

theorem integer {x : Arg} {n : Nat} (ok : x.index = some n) :
    ∃ d, x.numeric = some d ∧ ArraySearch.truncate d = .natural n := by
  rw [Arg.index] at ok
  obtain ⟨d,hit,ok⟩ := Assign.bind_some_iff.mp ok
  refine ⟨d,hit,?_⟩
  cases q : ArraySearch.truncate d <;> rw [q] at ok <;> cases ok <;> rfl
end JsProof.Test262.TypedSetOffset
