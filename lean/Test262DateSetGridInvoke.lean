import ObjectDenseApply
import ObjectDateNonFinite
import Test262DateSetGridRealm

/-!
One iteration. The direct call case has one argument. The apply case
uses an independent dense slice, writes its last own data property and
forwards the indexed values with the new Date as receiver. The Date
is created before the slice. Both objects remain in the next world.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.DateSetGrid
open Objects Objects.Dates Objects.Dates.NonFinite
open ArrayCallback.Dense (base buffer)
open FunctionDispatch (run Invoke)
open FunctionDispatch.Effects (provide)
open FunctionDispatch.DenseApply (forwarded collected overwrite)
open GeneratorMeta (key)

abbrev W := World Unit
def vals (xs : List Nat) := xs.map (fun x => (Epoch.finite (Int.ofNat x)).value)
def arrayProto := some table.realm.arrayProto

variable {m : Method} {w u t : W} {i : ObjectId} {n : Int} {p : Parts}
  {xs : List Nat} {b : Bad} {over : Option Nat} {input : Dates.Input}

structure Forwarding (m : Method) (i j : ObjectId) (w : W) (vs : List Objects.Value) : Prop where
  loaded : table.realm.calls 43 = true ∧ ∀ call,
    Get call w.heap (table.fn m) (key "apply") (.object (table.fn m)) 2
      (.normal (.object 43),w.heap)
  reads : ∀ call, FunctionDispatch.Effects.Collected (base call) w.heap j
    vs.length vs w.heap
  same : ∀ call (invoke : Invoke Unit),
    run (fun _ => table.realm.calls) (provide (base call) vs.length) invoke
      w.heap (.object i) (.apply (.object j)) (.object (table.fn m)) =
      invoke w.heap (table.fn m) (.object i) vs

inductive Packed (m : Method) (i : ObjectId) (w : W) :
    List Nat → Option Nat → Bad → W → Prop where
  | direct {b : Bad} : Packed m i w [] none b w
  | apply {b : Bad} {t : W} {old : Nat} {vs : List Nat} {j : ObjectId} {prior : Object} :
    prior = buffer arrayProto (vals vs ++ [(Epoch.finite (Int.ofNat old)).value]) →
    prior.own (Assign.indexKey vs.length) = some (.fresh (Epoch.finite (Int.ofNat old)).value) →
    j = w.heap.nodes.length → w.heap.node j = none →
    t = w.push (prior.put (Assign.indexKey vs.length)
      (.fresh (.primitive (.number b.number)))) none →
    t.heap.node j = some (buffer arrayProto (args vs b)) →
    Forwarding m i j t (args vs b) → Packed m i w vs (some old) b t

def shape (xs : List Nat) (over : Option Nat) : Bool :=
  if over.isSome then decide (xs.length < 4) else xs.isEmpty

theorem packed (a : Available m w) (i : ObjectId) (b : Bad)
    (listed : m.listed = true) (small : shape xs over = true) :
    ∃ t, Packed m i w xs over b t ∧ w.extendsHeap t := by
  cases over with
  | none =>
    cases xs with
    | nil => exact ⟨_,.direct,w.refl⟩
    | cons => cases small
  | some old =>
    have room : xs.length < 4 := of_decide_eq_true small
    have count : (vals xs).length = xs.length := by rw [vals,List.length_map]
    have short : (vals xs).length < 4 := by rw [count]; exact room
    have size : (args xs b).length ≤ Arrays.maxLength := by
      rw [args,List.length_append,List.length_map]
      exact Nat.le_trans room (by decide : 4 ≤ Arrays.maxLength)
    obtain ⟨own,put⟩ := overwrite arrayProto short (Epoch.finite (Int.ofNat old)).value
      (.primitive (.number b.number))
    rw [count] at own put
    obtain ⟨fresh,node,_,pres⟩ := w.pushed (buffer arrayProto (args xs b)) none
    refine ⟨_,.apply rfl own rfl fresh ?_ node
      ⟨(a.kept pres).loaded,fun call => collected call node size,
        fun call invoke => forwarded call invoke _ (a.ready.callable m listed) node size⟩,pres⟩
    rw [put]; rfl

structure Applied (input : Dates.Input) (m : Method) (xs : List Nat)
    (over : Option Nat) (b : Bad) (w t : W) : Prop where
  actions : ∃ n i u s,
    Construct input (.finite n) ∧ DateRealm.Created table.realm w (.finite n) i u ∧
    Packed m i u xs over b s ∧ DateTable.Invoked table m s i ∧
    Update m numeric s i (args xs b) (.normal .invalid) t ∧
    enter s (.object i) (args xs b) (setter m numeric) = some (.normal .invalid,t) ∧
    t.internal i = some .invalid ∧ DateTable.Read table t i .getTime .invalid .invalid
  others : w.extendsHeap t

theorem applied (a : Available m w) (b : Bad) (init : input.eval = some (.finite n))
    (pieces : decompose n = some p) (small : shape xs over = true)
    (ok : fits m xs = true) :
    ∃ t, Applied input m xs over b w t ∧ Available m t := by
  have listed : m.listed = true := by
    rw [fits,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
    exact ok.1.1.2
  obtain ⟨i,u,built,obj,_⟩ := DateTable.start a.ready init
  obtain ⟨s,pack,pres⟩ := packed (a.kept obj.extendsOld) i b listed small
  have h := (a.kept obj.extendsOld).kept pres
  obtain ⟨node,slot⟩ := pres.2 _ _ obj.holds.node
  have live : DateRealm.Holds table.realm s i (.finite n) :=
    ⟨node,slot.trans obj.holds.slot,obj.holds.valid⟩
  have changed := updated b live.slot pieces ok
  have later := h.written live
  have now : DateRealm.Holds table.realm (s.put i .invalid) i .invalid :=
    ⟨node,s.put_here _ _,trivial⟩
  refine ⟨_,⟨⟨n,i,u,s,built,obj,pack,DateTable.invoked h.ready listed node,changed,
    changed.run,now.slot,DateTable.time later.ready now⟩,?_⟩,later⟩
  have old := World.append obj.extendsOld pres
  refine ⟨old.1,fun j o found => ⟨(old.2 j o found).1,?_⟩⟩
  have ne : j ≠ i := by
    intro eq; rw [eq,obj.fresh] at found; cases found
  exact (s.put_other ne _).trans (old.2 j o found).2

end JsProof.Test262.DateSetGrid
