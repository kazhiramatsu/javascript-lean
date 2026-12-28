import Test262ArrayAlphabetRead

/-!
Pure coercions are certified for both hints. The object literal has
two different number-returning methods. String sort never reads its
valueOf result and global isNaN never uses the sort key.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayAlphabet
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)
open Assignments (ascii)

open ArraySort (SortKey Keyer)
open ArrayFlat (Reply Reads)

open Conversion (Hint)
open Conversion.Exotic (Converts)
open Objects.Strings (Coerced)

def witness : Object :=
  let o := plain.put Conversion.valueOfKey (.fresh (.object numberFn))
  o.put Conversion.toStringKey (.fresh (.object stringFn))

def methods (h : Memory) :=
  checkedField h itemId (.symbol Symbols.Constant.toPrimitive.id) .undef &&
  checkedField h itemId Conversion.valueOfKey (.object numberFn) &&
  checkedField h itemId Conversion.toStringKey (.object stringFn)

def Program.invoke (p : Program) (h : Memory) (fn self : V) (args : List V) : Option Reply := do
  guard (decide (self = .object itemId ∧ args = []))
  let o ← p.object
  if fn = .object numberFn then return (.normal (.primitive (.number o.numeric)),h)
  guard (decide (fn = .object stringFn))
  return (.normal (.primitive (.number o.string)),h)

def Program.ops (p : Program) : Objects.Strings.Ops State where
  codec := ⟨NumberText.render,fun _ => none,NumericText.toNumber⟩
  conversion := {
    get := fun h i k => Objects.get IteratorCells.invoke h i k (.object i) h.nodes.length
    callable := fun _ f => decide (f = .object numberFn ∨ f = .object stringFn)
    call := p.invoke}
  toPrimitive := Symbols.Constant.toPrimitive.id
  isRegExp _ _ := none

def Program.prim (p : Program) (hint : Hint) : V → Option V
  | .object i => do
    guard (decide (i = itemId))
    let o ← p.object
    return .primitive (.number (if hint = .string then o.string else o.numeric))
  | v => some v

theorem converted {p : Program} {h hint v x}
    (ok : methods h = true) (hit : p.prim hint v = some x) :
    Converts p.ops.conversion p.ops.toPrimitive h (some hint) v (.normal x,h) := by
  cases v with
  | primitive _ | symbol _ => cases hit;rfl
  | object i =>
    rw [Program.prim] at hit
    obtain ⟨_,id,hit⟩ := unpack hit
    have eq := of_decide_eq_true (guarded id)
    subst i
    cases found : p.object with
    | none => rw [found] at hit;cases hit
    | some o =>
      rw [found] at hit
      cases hit
      rw [methods,Bool.and_eq_true,Bool.and_eq_true] at ok
      refine Conversion.Exotic.FromObject.fallback
        (get_iff.mp (checked_get ok.1.1)) rfl (.immediate ?_)
      cases hint with
      | string =>
        apply Conversion.Attempts.called (out:=(.normal (.primitive (.number o.string)),h))
          (get_iff.mp (checked_get ok.2)) rfl
        change p.invoke h _ _ _ = _
        rw [Program.invoke,found]
        rfl
      | number =>
        apply Conversion.Attempts.called (out:=(.normal (.primitive (.number o.numeric)),h))
          (get_iff.mp (checked_get ok.1.2)) rfl
        change p.invoke h _ _ _ = _
        rw [Program.invoke,found]
        rfl

def Program.asString (p : Program) (v : V) : Option Text := do
  let x ← p.prim .string v
  let .normal s ← p.ops.codec.asText x | none
  return s

def Program.nan (p : Program) (v : V) : Option Bool := do
  let x ← p.prim .number v
  let .normal n ← p.ops.codec.asNumber x | none
  return n.isNaN

theorem string_ok {p : Program} {h v s}
    (ok : methods h = true) (hit : p.asString v = some s) :
    Coerced p.ops h v .string p.ops.codec.asText (.normal s,h) := by
  obtain ⟨x,read,hit⟩ := unpack hit
  obtain ⟨z,coerce,hit⟩ := unpack hit
  cases z <;> cases hit
  exact .value (converted ok read) coerce

theorem nan_ok {p : Program} {h v b}
    (ok : methods h = true) (hit : p.nan v = some b) :
    ∃ n, Coerced p.ops h v .number p.ops.codec.asNumber (.normal n,h) ∧ n.isNaN = b := by
  obtain ⟨x,read,hit⟩ := unpack hit
  obtain ⟨z,coerce,hit⟩ := unpack hit
  cases z <;> cases hit
  exact ⟨_,.value (converted ok read) coerce,rfl⟩
end JsProof.Test262.ArrayAlphabet
