import FlowTemporalSpanSeriesDeclare

/-!
Compose instructions with a local environment. Segments retain all bindings
and objects at the boundary between two program fragments.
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

abbrev Item := Instruction × Hint
variable {item : Instruction} {hint : Hint} {xs ys : List Item}

def instruction (strict : Bool) (ctx : Context) (m : Host) (fn : ObjectId)
    (loc : Env ObjectId) : Item → Code S (Env ObjectId)
  | (.declare x src,_) => (initial strict ctx m src).bind fun i => .done ((x,i)::loc)
  | (.compare x y q,hint) => seq (invoke strict ctx m.base fn loc x y q hint) (.done loc)

def effect (strict : Bool) (ctx : Context) (m : Host)
    (fn : ObjectId) (loc : Env ObjectId) (dest : Env ObjectId)
    (w t : World S) (hint : Hint) : Instruction → Prop
  | .declare x src => src.family = ctx.family ∧ Path strict m w src ∧
      ∃ i a, Built src a ∧ Created m.base w a i t ∧ (x,i)::loc = dest
  | .compare x y q => Invoked strict ctx m.base fn loc x y q hint w t ∧ loc = dest

theorem instruction_iff :
    Flow.Runs sys (instruction strict ctx m fn loc (item,hint)) w dest t ↔
      effect strict ctx m fn loc dest w t hint item := by
  cases item with
  | declare x src =>
    rw [instruction,Flow.Runs.bind_iff,effect]
    constructor
    · rintro ⟨i,_,start,done⟩
      cases done
      obtain ⟨same,path,a,read,made⟩ := initial_iff.mp start
      exact ⟨same,path,i,a,read,made,rfl⟩
    · rintro ⟨same,path,i,a,read,made,rfl⟩
      exact ⟨i,t,initial_iff.mpr ⟨same,path,a,read,made⟩,.done⟩
  | compare x y q =>
    rw [instruction,seq_iff,effect]
    constructor
    · rintro ⟨_,called,done⟩
      cases done
      exact ⟨invoke_iff.mp called,rfl⟩
    · rintro ⟨invoked,rfl⟩
      exact ⟨_,invoke_iff.mpr invoked,.done⟩

def compile (strict : Bool) (ctx : Context) (m : Host)
    (fn : ObjectId) (loc : Env ObjectId) : List Item → Code S (Env ObjectId)
  | [] => .done loc
  | item::xs => (instruction strict ctx m fn loc item).bind fun next =>
    compile strict ctx m fn next xs

def Segment (strict : Bool) (ctx : Context) (m : Host)
    (fn : ObjectId) (loc : Env ObjectId) (xs : List Item)
    (w : World S) (dest : Env ObjectId) (t : World S) : Prop :=
  TemporalWorld.Trace (compile strict ctx m fn loc xs) w dest t

theorem append :
    Segment strict ctx m fn loc (xs ++ ys) w dest t ↔
      ∃ endLoc mid, Segment strict ctx m fn loc xs w endLoc mid ∧
        Segment strict ctx m fn endLoc ys mid dest t := by
  induction xs generalizing w loc with
  | nil =>
    rw [List.nil_append]
    constructor
    · exact fun run => ⟨_,_,TemporalWorld.trace_iff.mpr .done,run⟩
    · rintro ⟨_,_,left,right⟩
      cases TemporalWorld.trace_iff.mp left
      exact right
  | cons item xs ih =>
    rw [Segment,List.cons_append,compile,TemporalWorld.bind_iff]
    constructor
    · rintro ⟨_,_,one,rest⟩
      obtain ⟨endLoc,mid,steps,tail⟩ := ih.mp rest
      exact ⟨endLoc,mid,TemporalWorld.bind_iff.mpr ⟨_,_,one,steps⟩,tail⟩
    · rintro ⟨endLoc,mid,left,right⟩
      rw [Segment,compile,TemporalWorld.bind_iff] at left
      obtain ⟨_,_,one,more⟩ := left
      exact ⟨_,_,one,ih.mpr ⟨_,_,more,right⟩⟩

end JsProof.Test262.TemporalSpanSeriesComposition
