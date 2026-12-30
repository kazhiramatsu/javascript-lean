import ObjectIntlChoicePair

/-!
Destructuring [input, expected, label = String(input)]. In the pair
case the third next is required and reports done. In the triple case
three values are consumed and IteratorClose runs with [[Done]]=false.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options.Triple
open Iteration
open Assignment.Closing (Hooks Closed close_iff)
open IteratorResult (doneKey valueKey)
open Loop (layout initial)
open Choice (World Taken)

def first (sym : SymbolId) (xs : List Value) : World := Indexed.start (initial sym xs) 8 .value

def Short (sym : SymbolId) (a b : Value) : Prop :=
  Trials.Input sym [a,b] ∧ ∃ i w j t k u,
    Taken (first sym [a,b]) a i w ∧ Taken w b j t ∧
    Indexed.Step (Indexed.plain layout) t (k,u) ∧
    Indexed.read u.heap k doneKey = some (.primitive (.flag true)) ∧ u.cursor.source = none

theorem short (sym : SymbolId) (a b : Value) : Short sym a b := by
  have h := Trials.materialized sym [a,b] (by change 2 ≤ Arrays.maxLength; decide)
  obtain ⟨z,steps,_,done⟩ := h.steps
  cases steps with
  | more q l v rest =>
    cases rest with
    | more q' l' v' last =>
      cases last with
      | stop final read => exact ⟨h,_,_,_,_,_,z,⟨q,l,v⟩,⟨q',l',v'⟩,final,read,done⟩

def Full (sym : SymbolId) (a b c : Value) : Prop :=
  Trials.Input sym [a,b,c] ∧ ∃ i w j t k u,
    Taken (first sym [a,b,c]) a i w ∧ Taken w b j t ∧ Taken t c k u ∧
    u.cursor.source = some 8 ∧
    ∀ hooks : Hooks Unit, Closed hooks u.heap 12 (.normal ()) (.normal (),u.heap)

theorem take {w : World} {xs : List Value} {v : Value} (small : xs.length ≤ ArraySearch.limit)
    (live : w.cursor.source = some 8) (kind : w.cursor.kind = .value)
    (node : w.heap.node 8 = some (Loop.array xs))
    (bound : w.cursor.index < xs.length)
    (slot : (Loop.array xs).own (Assign.indexKey w.cursor.index) = some (.fresh v)) :
    let u := Indexed.emit layout (Indexed.advance w w.cursor.index) v false
    Taken w v u.1 u.2 := by
  have size : Indexed.size w.heap 8 = some xs.length :=
    Indexed.Literal.length node rfl small
  have len : (Indexed.plain layout).length w 8 = some (xs.length,w) :=
    congrArg (fun x => x.map (fun i => (i,w))) size
  let t := Indexed.advance w w.cursor.index
  have data : (Indexed.plain layout).element t 8 w.cursor.index = some (v,t) :=
    congrArg (fun x => x.map (fun val => (val,t))) (Indexed.Literal.read_data node slot)
  have made := (Indexed.emitted layout t v false).2
  refine ⟨.emit (a:=8) live len small bound ?_,
    Indexed.Literal.read_data (w:=true) (c:=true) (e:=true) made.2.1 rfl,
    Indexed.Literal.read_data (w:=true) (c:=true) (e:=true) made.2.1 rfl⟩
  rw [kind]
  exact .value data


theorem full (sym : SymbolId) (a b c : Value) : Full sym a b c := by
  let items := [a,b,c]
  let one := Indexed.emit layout (Indexed.advance (first sym items) 0) a false
  let two := Indexed.emit layout (Indexed.advance one.2 1) b false
  let three := Indexed.emit layout (Indexed.advance two.2 2) c false
  have small : (items.map some).length ≤ Arrays.maxLength := by
    change 3 ≤ Arrays.maxLength; decide
  have bound : items.length ≤ ArraySearch.limit := by change 3 ≤ ArraySearch.limit; decide
  have slot (i : Nat) (below : i < 3) :
      (Loop.array items).own (Assign.indexKey i) = (Arrays.slot (items.map some) i).map Descriptor.fresh := by
    unfold Loop.array ArrayCallback.Dense.buffer
    rw [Arrays.build_slot _ _ small (Nat.lt_of_lt_of_le below small)]
  refine ⟨Trials.materialized _ _ (by change 3 ≤ Arrays.maxLength; decide),
    one.1,one.2,two.1,two.2,three.1,three.2,
    take bound rfl rfl rfl (Nat.zero_lt_succ _) (slot 0 (by decide)),
    take bound rfl rfl rfl (Nat.succ_lt_succ (Nat.zero_lt_succ _)) (slot 1 (by decide)),
    take bound rfl rfl rfl (Nat.lt_succ_self _) (slot 2 (by decide)),rfl,fun hooks => ?_⟩
  apply close_iff.mp
  rfl

end JsProof.Objects.Intl.Options.Triple
