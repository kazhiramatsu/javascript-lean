import Test262TypedRABExhaustedRead

/-!
One typed values iterator is held across mutations. A live request
consults the fresh buffer. Once done, no subsequent Get or validation
of the view occurs and each request creates a fresh terminal result.
This remains true even if the new witness is out of bounds.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABExhausted
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open Resizable (Block Resize resized)
open DataViews (zeros)
open IteratorResize (Region owner iterator layout heap request)
open IteratorIndexed (Level)
open TypedRABLength (Shape)
open KeyedTable.Read (take word datum Reader)
open IteratorResize.Read (nat)

open IteratorPlan (staticRead)
open IteratorResult (doneKey valueKey)
open IteratorIndexed (inherited base method_found)
open StringScripts (getter)

def iteratorId := (iterator .value).id

def ask (p : Program) (le : Bool) (b : Block) (w : Level) (done : Bool) (v : Datum) :
    Option Level := do
  guard (inherited w iteratorId)
  let .normal (j,t) ← request p.region .int8 le b w | none
  guard (decide (staticRead t.heap j doneKey = some (.primitive (.flag done))))
  guard (decide (staticRead t.heap j valueKey = some (.primitive v)))
  guard (decide (t.cursor.source.isNone = done))
  return t

structure Reply (p : Program) (le : Bool) (b : Block) (w : Level)
    (done : Bool) (v : Datum) (j : ObjectId) (t : Level) : Prop where
  method : Get getter w.heap iteratorId IteratorObjects.nextKey (.object iteratorId)
    w.heap.nodes.length (.normal (.object base.nextId),w.heap)
  invoke : request p.region .int8 le b w = some (.normal (j,t))
  status : Get getter t.heap j doneKey (.object j) t.heap.nodes.length
    (.normal (.primitive (.flag done)),t.heap)
  result : Get getter t.heap j valueKey (.object j) t.heap.nodes.length
    (.normal (.primitive v),t.heap)
  finished : t.cursor.source.isNone = done

variable {p : Program} {le done : Bool} {b : Block} {w t : Level} {v : Datum} {j : ObjectId}

theorem answered (ok : ask p le b w done v = some t) : ∃ j, Reply p le b w done v j t := by
  obtain ⟨_,method,rest⟩ := unpack ok
  obtain ⟨completion,ran,rest⟩ := unpack rest
  cases completion with
  | normal out =>
    obtain ⟨id,t'⟩ := out
    obtain ⟨_,flag,rest⟩ := unpack rest
    obtain ⟨_,item,rest⟩ := unpack rest
    obtain ⟨_,state,last⟩ := unpack rest
    cases last
    exact ⟨_,method_found (guarded method),ran,
      IteratorPlan.static_get (of_decide_eq_true (guarded flag)) _,
      IteratorPlan.static_get (of_decide_eq_true (guarded item)) _,
      of_decide_eq_true (guarded state)⟩
  | _ => cases rest

theorem terminal (closed : w.cursor.source = none) (r : Region) (le : Bool) (b : Block) :
    let result := Indexed.finish layout w
    request r .int8 le b w = some (.normal result) ∧
      result.2.cursor.source = none ∧
      IteratorResult.Created w.heap layout.object .undef true result.1 result.2.heap :=
  ⟨Indexed.view_closed closed _ _ _,closed,IteratorResult.created _ _ _ _⟩

theorem Reply.closed (ran : Reply p le b w true v j t) : t.cursor.source = none := by
  cases eq : t.cursor.source with
  | none => rfl
  | some =>
    have ok := ran.finished
    rw [eq] at ok
    cases ok

theorem Reply.again (ran : Reply p le b w done v j t) (closed : w.cursor.source = none) :
    done = true ∧ v = .undef ∧ t.cursor.source = none ∧
    IteratorResult.Created w.heap layout.object .undef true j t.heap := by
  obtain ⟨exited,remains,result⟩ := terminal closed p.region le b
  have equal := ran.invoke.symm.trans exited
  have shape := Objects.Completion.normal.inj (Option.some.inj equal)
  have first : j = (Indexed.finish layout w).1 := congrArg Prod.fst shape
  have second : t = (Indexed.finish layout w).2 := congrArg Prod.snd shape
  rw [← first,← second] at result
  rw [← second] at remains
  obtain ⟨readValue,readDone⟩ := result.reads getter
  have room : 1 ≤ t.heap.nodes.length := by
    rw [second]
    change 1 ≤ (w.heap.nodes ++ [_]).length
    rw [List.length_append]
    exact Nat.le_add_left _ _
  have x := (get_iff.mp ran.result).symm.trans (get_iff.mp (readValue.mono room))
  have d := (get_iff.mp ran.status).symm.trans (get_iff.mp (readDone.mono room))
  cases x
  cases d
  exact ⟨rfl,rfl,remains,result⟩
end JsProof.Test262.TypedRABExhausted
