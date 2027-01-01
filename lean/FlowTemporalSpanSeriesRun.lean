import FlowTemporalSpanSeriesSegment

/-!
Forgetting offsets recovers exactly the original relation at both worlds.
The offsets are existential only in this backwards-compatible view.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSpanSeriesComposition
open Objects Objects.Temporal TemporalSpanSeries
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point Held Created)
open TemporalInvalid (Realm Site Live)
open Objects.Temporal.Options (Measure Field Step)
open TemporalPrecision (Bag Pristine Inspect Seen Bound Env Context)
open Objects.Temporal.SpanSeries (Units Request)
open GeneratorMeta (V)
open TemporalShiftSeries (Host Api)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u v z : World S} {m : Host} {fn i j : ObjectId}
  {r : Realm} {f : Family} {a b : Point} {strict since : Bool} {q : Query} {s : Units}
  {d : Duration} {ctx : Context} {loc dest : Env ObjectId} {bag : Bag} {sys : Machine S}
  {arg : Operand} {p : TemporalSpanSeries.Program} {src : Source} {x : String} {value : V}

variable {xs : List Item} {ls : List Instruction} {endLoc : Env ObjectId}

def Executes (strict : Bool) (ctx : Context) (m : Host) (fn : ObjectId)
    (loc : Env ObjectId) (ls : List Instruction) (w z : World S) :=
  ∃ xs dest, List.map Prod.fst xs = ls ∧ Segment strict ctx m fn loc xs w dest z

theorem project (segment : Segment strict ctx m fn loc xs w dest z) :
    Runs strict ctx m fn loc (xs.map Prod.fst) w z := by
  induction xs generalizing loc w with
  | nil =>
    cases TemporalWorld.trace_iff.mp segment
    exact .nil
  | cons item rest ih =>
    rcases item with ⟨ins,hint⟩
    rw [Segment,compile,TemporalWorld.bind_iff] at segment
    obtain ⟨_,_,one,tail⟩ := segment
    have h := instruction_iff.mp (TemporalWorld.trace_iff.mp one)
    cases ins with
    | declare =>
      obtain ⟨same,path,_,_,built,made,rfl⟩ := h
      exact .declare same path built made (ih tail)
    | compare =>
      obtain ⟨⟨_,_,_,_,lookup,site,_,_,call⟩,rfl⟩ := h
      exact .compare lookup site call (ih tail)

theorem execution_iff :
    Executes strict ctx m fn loc ls w z ↔ Runs strict ctx m fn loc ls w z := by
  constructor
  · rintro ⟨_,_,rfl,segment⟩
    exact project segment
  · intro run
    induction run with
    | nil => exact ⟨[],_,rfl,TemporalWorld.trace_iff.mpr .done⟩
    | @declare _ w src a i t x loc ls z same api read made _ ih =>
      obtain ⟨xs,dest,items,rest⟩ := ih
      refine ⟨(.declare x src,0,0)::xs,dest,?_,?_⟩
      · rw [List.map_cons,items]
      rw [Segment,compile,TemporalWorld.bind_iff]
      exact ⟨_,_,TemporalWorld.trace_iff.mpr
        (instruction_iff.mpr ⟨same,api,_,_,read,made,rfl⟩),rest⟩
    | @compare x loc i a b y v q _ w t ls z key site call _ ih =>
      obtain ⟨xs,dest,items,rest⟩ := ih
      refine ⟨(.compare x y q,a.offset,b.offset)::xs,dest,?_,?_⟩
      · rw [List.map_cons,items]
      rw [Segment,compile,TemporalWorld.bind_iff]
      exact ⟨_,_,TemporalWorld.trace_iff.mpr (instruction_iff.mpr
        ⟨⟨_,_,_,_,key,site,rfl,(fun _ _ => rfl),call⟩,rfl⟩),rest⟩

theorem deterministic (one : Segment strict ctx m fn loc xs w dest t)
    (two : Segment strict ctx m fn loc xs w endLoc u) : dest = endLoc ∧ t = u :=
  TemporalWorld.unique one two

def count : List Instruction → Nat
  | [] => 0
  | .declare .. :: tail => 1 + count tail
  | .compare .. :: tail => 3 + count tail

theorem post (run : Runs strict ctx m fn loc ls w z) :
    w.extendsHeap z ∧ z.heap.nodes.length = w.heap.nodes.length + count ls ∧
      z.symbol = w.symbol := by
  induction run with
  | nil => exact ⟨World.unchanged _,rfl,rfl⟩
  | declare _ _ _ made _ ih =>
    obtain ⟨_,len,same⟩ := TemporalDeltaComposition.spawned made
    exact ⟨World.append (TemporalDeltaComposition.after_create made).1 ih.1,
      by rw [ih.2.1,len,count,Nat.add_assoc],ih.2.2.trans same⟩
  | compare _ _ step _ ih =>
    obtain ⟨heap,len,same,_⟩ := frame step
    exact ⟨World.append heap ih.1,by rw [ih.2.1,len,count,Nat.add_assoc],ih.2.2.trans same⟩

end JsProof.Test262.TemporalSpanSeriesComposition
