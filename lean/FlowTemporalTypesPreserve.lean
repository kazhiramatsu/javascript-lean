import FlowTemporalTypesSamples

/-!
Every completed attempt adds exactly one assertion error after any
argument allocations. The pre-existing objects and their internal
slots survive each transition. The final length read changes no state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTypesComposition
open Objects Objects.Temporal TemporalWorld TemporalTypes
open TemporalInvalid (Site Realm Ready)
open GeneratorMeta (V key ascii)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u v z : World S}
  {r : TemporalInvalid.Realm} {s : Site} {e : TypeErrorInfo} {strict present : Bool}
  {p : TemporalTypes.Program} {x : V} {i j : ObjectId} {a : Attempt}
  {form : Form} {out : Stage} {args : List V} {xs ys : Bag}

open TemporalInvalidComposition (construction_preserves prior_preserves)
variable {as : List Attempt} {vs : List V} {sub : Bool} {n j0 : Nat}

theorem duration_preserves (run : ToDuration r w xs i sub t) : w.extendsHeap t := by
  obtain ⟨_,_,_,_,_,made,next⟩ := run
  have kept := made.state.2.2.2.2.2.2
  split at next
  next =>
    obtain ⟨_,neg⟩ := next
    exact World.append kept neg.state.2.2.2.2.2.2
  next => cases next; exact kept

theorem operands_preserve (op : Operands r s w form args u out v) :
    w.extendsHeap u ∧ u.extendsHeap v := by
  cases op with
  | bare | utc | iso => exact ⟨World.unchanged _,World.unchanged _⟩
  | diff _ _ made _ copy => exact ⟨construction_preserves made,prior_preserves copy⟩
  | fromSlot _ _ made => exact ⟨construction_preserves made,World.unchanged _⟩
  | calendar _ _ _ made => exact ⟨(TemporalFields.retained made).1,World.unchanged _⟩
  | amount _ made convert => exact ⟨(TemporalFields.retained made).1,duration_preserves convert⟩
  | compare _ _ left right first second =>
    exact ⟨World.append (TemporalFields.retained left).1 (TemporalFields.retained right).1,
      World.append (duration_preserves first) (duration_preserves second)⟩

theorem exception_heap (run : Invoke strict present r e s i a x w t) :
    ∃ v, w.extendsHeap v ∧ t = v.push (TemporalInvalid.rangeObject (errors r e a.fault)) none := by
  obtain ⟨_,v,_,_,call⟩ := run
  obtain ⟨first,second⟩ := operands_preserve call.evaluated
  obtain ⟨_,raised,_⟩ := call.caught
  unfold TemporalInvalid.raiseRange at raised
  cases raised
  exact ⟨_,World.append first second,rfl⟩

theorem invoke_preserves (run : Invoke strict present r e s i a x w t) : w.extendsHeap t := by
  obtain ⟨_,kept,rfl⟩ := exception_heap run
  exact World.append kept (World.push_preserves _ _ _)

theorem trials_preserve (run : TemporalTypes.Calls strict r e s i x as w t) :
    w.extendsHeap t := by
  induction run with
  | nil => exact World.unchanged _
  | more head _ tail => exact World.append (invoke_preserves head) tail

theorem initial_preserves (run : Initial strict r e p i w t) : w.extendsHeap t := by
  unfold Initial at run
  split at run
  next => exact invoke_preserves run
  next => cases run; exact World.unchanged _

theorem loop_preserves (run : Walk (iteration strict r e p i) j n w j0 vs t) :
    w.extendsHeap t := by
  induction run with
  | done => exact World.unchanged _
  | more _ _ _ first _ rest => exact World.append (trials_preserve first) rest

end JsProof.Test262.TemporalTypesComposition
