import Test262ArraySortPairSyntax

/-!
Two dense positions, one borrowed global value, and a plain alias
object with its own toString method. A separate counter slot changes
during conversion. It cannot alias an array index or the toString
method. Array reads, ordering and writes use the ordinary sort rules.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortPair
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open IteratorCells (State Memory plain literal)
open IteratorCells.Id (source arrayProto root control mapFn global)
open ArrayThis.Read (eq3 returned)
open ArrayThis (checkedField checked_get methodId variableSlot)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open ArraySort.Abort (Allowed)
open TypedArrays.Order (Query)
open TypedArrays.Order.Abort (issue)
open ArraySort (Keyer SortKey)
open ArraySortHooks (Reads)
set_option exponentiation.threshold 4096

def data (x : Nat) : V := .primitive (.number (.ofNat x))

def Program.items : Program → List V
  | .numeric x y => [data x,data y]
  | .calls .. => [.object control,.object control]

def Program.argument : Program → V
  | .numeric .. => .object mapFn
  | .calls .. => .undef

def Program.keyer (p : Program) : Keyer := fun v =>
  match p,v with
  | .numeric ..,.primitive (.number x) => some (.numeric x.rank)
  | .calls s _,.object i => if i = control then some (.text s) else none
  | _,_ => none

def target := plain.put Conversion.toStringKey (.fresh (.object mapFn))

def Program.vars (p : Program) :=
  let o := plain.put (key "undefined") (.data .undef false false false)
  match p with
  | .numeric .. => variableSlot o (key "global") (.object global)
  | .calls .. => variableSlot o (key "object") (.object control)

def Program.start (p : Program) : Memory :=
  let a := Arrays.build (some arrayProto) 2 (p.items.map some)
  let h := (ArraySortHooks.initial.setNode source a).setNode global p.vars
  (h.setNode mapFn ArrayAt.fn).setNode control target

def Program.ops (p : Program) : ArraySort.Ops State where
  range := {ArrayCopy.range .plain ArrayCopy.inactive with edit := IteratorMutate.edit}
  comparison := fun _ cb => if cb = p.argument then some (some p.keyer) else none

def Program.request (p : Program) : ArraySort.Request := ⟨.sort,.object source,p.argument⟩
def Program.plan (p : Program) : ArraySort.Plan := ⟨.sort,source,source,2,p.keyer⟩

def Program.Before (p : Program) :=
  Reads p.start source (key "sort") (.object methodId) ∧
  ArraySort.prepare p.ops p.start p.request = some (.normal p.plan,p.start) ∧
  ArraySort.Visits p.ops p.plan p.start 0 [] (.normal p.items,p.start) 2

theorem Program.before (p : Program) : p.Before := by
  have legal : Reads p.start source (key "sort") (.object methodId) := by
    apply checked_get
    cases p <;> rfl
  have setup : ArraySort.prepare p.ops p.start p.request = some (.normal p.plan,p.start) := by
    cases p <;> rfl
  have captured : ArraySort.scan p.ops p.plan p.start 0 [] 2 = some (.normal p.items,p.start) := by
    cases p <;> rfl
  obtain ⟨n,reads,_⟩ := ArraySort.scan_iff.mp captured
  have size : n = 2 := ArraySort.normal_count reads
  cases size
  exact ⟨legal,setup,reads⟩

def Program.written (p : Program) : Option Memory := do
  let xs ← ArraySort.sorted p.keyer p.items
  let (.normal (),u) ← ArrayRange.perform p.ops.range p.start (ArraySort.script p.plan xs) | none
  return u

def Program.After (p : Program) (u : Memory) :=
  ∃ xs, ArraySort.Ordered p.keyer p.items xs ∧
    ArrayRange.Steps p.ops.range p.start (ArraySort.script p.plan xs) (.normal (),u)

theorem Program.after {p : Program} {u : Memory} (ok : p.written = some u) : p.After u := by
  obtain ⟨xs,run,ok⟩ := unpack ok
  obtain ⟨⟨done,h⟩,perform,tail⟩ := unpack ok
  cases done with
  | normal v =>
    cases tail
    exact ⟨xs,ArraySort.sorted_iff.mp run,ArrayRange.perform_iff.mp perform⟩
  | _ => cases tail

theorem Program.executed {p : Program} {u : Memory} (ok : p.After u) :
    ArraySort.Executes p.ops p.start p.request (.normal (.object source),u) 2 := by
  obtain ⟨xs,order,writes⟩ := ok
  exact .ordered p.before.2.1 p.before.2.2 order writes

end JsProof.Test262.ArraySortPair
