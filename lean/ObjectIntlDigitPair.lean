import ObjectIntlTrials

/-!
A pair binding consumes exactly two not-done results, then looks up
return on the array iterator. It does not call next a third time.
Absent return preserves the normal binding completion.
-/
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Digits.Pair
open Intl.Options.Loop (initial layout array)
open Iteration
open IteratorResult (doneKey valueKey)
open Options (field)
open Indexed (Step World)

def current (sym : SymbolId) (x y : Value) := Indexed.start (initial sym [x,y]) 8 .value

def Received (w t : World Unit) (v : Value) :=
  ∃ j, Step (Indexed.plain layout) w (j,t) ∧
    Indexed.read t.heap j doneKey = some (.primitive (.flag false)) ∧
    Indexed.read t.heap j valueKey = some v

def Bound (sym : SymbolId) (x y : Value) :=
  Arrays.literal (some 7) [some x,some y] = some (array [x,y]) ∧
  (∀ call, Get call (initial sym [x,y]) 8 (.symbol sym) (.object 8)
    2 (.normal (.object 9),initial sym [x,y])) ∧
  (∀ call, Get call (initial sym [x,y]) 12 (field "next") (.object 12)
    2 (.normal (.object 11),initial sym [x,y])) ∧
  ∃ t u, Received (current sym x y) t x ∧ Received t u y ∧
    u.cursor.source = some 8 ∧
    ∀ call, Get call u.heap 12 (field "return") (.object 12) 3 (.normal .undef,u.heap)

theorem bound (sym : SymbolId) (x y : Value) : Bound sym x y := by
  have lit := Options.Trials.materialized sym [x,y] (by exact (by decide : 2 ≤ Arrays.maxLength))
  let first := Indexed.emit layout (Indexed.advance (current sym x y) 0) x false
  let last := Indexed.emit layout (Indexed.advance first.2 1) y false
  have size (w : World Unit) (node : w.heap.node 8 = some (array [x,y])) :
      (Indexed.plain layout).length w 8 = some (2,w) :=
    congrArg (fun a => a.map (fun v => (v,w)))
      (Indexed.Literal.length (n:=2) node rfl (by decide))
  have item (w : World Unit) (node : w.heap.node 8 = some (array [x,y])) (i : Nat) (v : Value)
      (slot : (array [x,y]).own (Assign.indexKey i) = some (.fresh v)) :
      (Indexed.plain layout).element w 8 i = some (v,w) :=
    congrArg (fun a => a.map (fun b => (b,w))) (Indexed.Literal.read_data node slot)
  refine ⟨lit.literal,lit.getIterator,lit.next,first.2,last.2,?_,?_,rfl,fun _ => get_iff.mpr rfl⟩
  · exact ⟨first.1,.emit (a:=8) rfl (size _ rfl) (by decide) (Nat.zero_lt_succ _) (.value (item _ rfl 0 x rfl)),rfl,rfl⟩
  · exact ⟨last.1,.emit (a:=8) rfl (size _ rfl) (by decide) (Nat.lt_succ_self 1) (.value (item _ rfl 1 y rfl)),rfl,rfl⟩

end JsProof.Objects.Intl.Digits.Pair
