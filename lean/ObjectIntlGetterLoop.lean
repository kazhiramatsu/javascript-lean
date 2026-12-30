import ObjectIntlGetterAttempt
import ObjectIteratorIndexedDrain
import ObjectArrayDenseTrace

/-!
A for-of projection with one caught exception per element. Each values
iterator step observes the current heap. The next step receives the heap
left after constructing and identifying the previous exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options.Loop
open Values (Text)
open Iteration
open Assign (lengthKey indexKey)
open ArrayCallback
open IteratorResult (doneKey valueKey)

def cell (name : Text) := Value.primitive (.text name)
def probe (name : Text) : Getter := ⟨.string name,true,false⟩
def test (s : Service) (name : Text) := (probe name).reached s (keys s)

def layout : Indexed.Layout := ⟨0,7⟩
def array (xs : List Value) := Dense.buffer (some 7) xs
abbrev Store := Heap Unit
abbrev State := Indexed.World Unit

def initial (symbol : SymbolId) (xs : List Value) : Store :=
  ⟨realm ++ [{prototype:=some 0,properties:=[(.symbol symbol,.data (.object 9) true false true)]},
    array xs,({} : Object), {prototype:=some 0,properties:=[(field "next",.data (.object 11) true false true)]},
    ({} : Object),{prototype:=some 10}],()⟩

inductive Walk (s : Service) : State → List Text → State → Prop where
  | done : Indexed.Step (Indexed.plain layout) w (j,z) →
      Indexed.read z.heap j doneKey = some (.primitive (.flag true)) → Walk s w [] z
  | next : Indexed.Step (Indexed.plain layout) w (j,t) →
      Indexed.read t.heap j doneKey = some (.primitive (.flag false)) →
      Indexed.read t.heap j valueKey = some (cell name) →
      Asserted s false (probe name) t.heap →
      Walk s {t with heap:=(probe name).finish t.heap} rest z → Walk s w (name::rest) z

private theorem read_data {h : Store} {i k o v} (node : h.node i = some o)
    (own : o.own k = some (.fresh v)) : Indexed.read h i k = some v := by
  have path : Search h i k 1 (some ⟨i,.fresh v⟩) := .own node own
  have room : 1 ≤ h.nodes.length := Nat.le_trans (Nat.succ_pos _) (Heap.node_lt node)
  rw [Indexed.read,(path.mono room).run]
  rfl

private theorem size {h : Store} {xs : List Value} (node : h.node 8 = some (array xs))
    (small : xs.length ≤ ArraySearch.limit) : Indexed.size h 8 = some xs.length := by
  let len := Arrays.lengthDesc xs.length true
  have path : Search h 8 lengthKey 1 (some ⟨8,len⟩) := .own node rfl
  have room : 1 ≤ h.nodes.length := Nat.le_trans (Nat.succ_pos _) (Heap.node_lt node)
  rw [Indexed.size,Indexed.read,(path.mono room).run]
  change some (ArraySearch.toLength (ArraySearch.truncate (.ofNat xs.length))) = _
  rw [ArraySearch.length_nat small]

open Indexed (plain emit emitted advance finish stopped)
variable {h : Store} {k : Nat} {xs : List Value} {s : Service}

theorem consume (node : h.node 8 = some (array xs)) (ok : Frame h)
    (bound : xs.length ≤ Arrays.maxLength) {ns : List Text}
    (left : Dense.Suffix xs k (ns.map cell)) (all : ns.all (test s) = true) :
    ∃ z, Walk s ⟨h,⟨some 8,.value,k⟩⟩ ns z ∧
      z.heap.node 8 = some (array xs) ∧ z.cursor.source = none := by
  have small : xs.length ≤ ArraySearch.limit := Nat.le_trans bound (by decide)
  induction ns generalizing h k with
  | nil =>
    let w : State := ⟨h,⟨some 8,.value,k⟩⟩
    let last := finish layout (stopped w)
    have endStep := (emitted layout (stopped w) .undef true).2
    have len : (plain layout).length w 8 = some (xs.length,w) :=
      congrArg (fun x => x.map (fun i => (i,w))) (size node small)
    have atEnd : xs.length = k := left.1.symm
    exact ⟨last.2,.done (j:=last.1) (.exhausted (a:=8) rfl len small (Nat.le_of_eq atEnd))
      (read_data endStep.2.1 rfl),endStep.2.2.1 _ _ node,rfl⟩
  | cons n ns ih =>
    rw [List.all_cons,Bool.and_eq_true] at all
    rw [List.map_cons] at left
    obtain ⟨live,slot,more⟩ := left.next
    let w : State := ⟨h,⟨some 8,.value,k⟩⟩
    let v := cell n
    let next := emit layout (advance w k) v false
    have result := (emitted layout (advance w k) v false).2
    have keep : next.2.heap.node 8 = some (array xs) := result.2.2.1 _ _ node
    have entry : Frame next.2.heap := ok.alloc _
    have thrown : Asserted s false (probe n) next.2.heap :=
      assert_getter entry rfl rfl all.1
    obtain ⟨z,walk,endArray,closed⟩ := ih ((probe n).retained keep)
      ((probe n).return_frame entry) more all.2
    have len : (plain layout).length w 8 = some (xs.length,w) :=
      congrArg (fun x => x.map (fun i => (i,w))) (size node small)
    have sizeBound : (xs.map some).length ≤ Arrays.maxLength := by
      rw [List.length_map]; exact bound
    have own : (array xs).own (indexKey k) = some (.fresh v) := by
      rw [array,Dense.buffer,Arrays.build_slot _ _ sizeBound (Nat.lt_of_lt_of_le live bound),slot]
      rfl
    have readValue : (plain layout).element (advance w k) 8 k = some (v,advance w k) :=
      congrArg (fun x => x.map (fun a => (a,advance w k))) (read_data node own)
    exact ⟨z,.next (j:=next.1) (t:=next.2)
      (.emit (a:=8) rfl len small live (.value readValue))
      (read_data result.2.1 rfl) (read_data result.2.1 rfl) thrown walk,endArray,closed⟩

end JsProof.Objects.Intl.Options.Loop
