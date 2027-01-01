import FlowTemporalShiftSeriesSegment

/-!
The relation over all starting and ending worlds is deterministic. Evaluating
one closed plan yields its unique result without a candidate post-state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShiftSeriesComposition
open Objects Objects.Temporal TemporalShiftSeries
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Live Site Realm)
open TemporalHelpers (Helper)
open TemporalTypes (Bag Part Clean Access duration durationKeys negateDuration)
open TemporalDurationString (Stored Make fresh lookup Env reserve)
open TemporalDurationTables (site Advanced step advanced)
open TemporalStringPrecision (Bound bound)
open GeneratorMeta (key ascii V)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u z h : World S} {r : Realm} {e : Env} {g f : Family}
  {x y : Payload} {a : Init} {d : Duration} {i j k l : ObjectId} {strict sub : Bool}
  {b : Base} {arg : Operand} {q : Query} {p : TemporalShiftSeries.Program} {xs : Bag} {text : Text}
  {m : Host} {loc : Locations} {name : String} {val : V} {sys : Machine S}

variable {cs more : List Command} {dest state : Bindings}

def scriptPlan (strict : Bool) (m : Host) (f : Family) (state : Bindings)
    (cs : List Command) : Code S Unit :=
  (compile strict m f state cs).bind fun next => close m next.1 next.2

def Executes (strict : Bool) (m : Host) (f : Family) (w : World S) (e : Env)
    (loc : Locations) (cs : List Command) (z : World S) : Prop :=
  TemporalWorld.Trace (scriptPlan strict m f (e,loc) cs) w () z

theorem script_iff :
    Executes strict m f w e loc cs z ↔
      ∃ dest, Segment strict m f (e,loc) cs w dest z ∧ Locals m z dest.1 dest.2 := by
  rw [Executes,scriptPlan,TemporalWorld.bind_iff]
  constructor
  · rintro ⟨dest,_,body,final⟩
    obtain ⟨locals,rfl⟩ := close_iff.mp (TemporalWorld.trace_iff.mp final)
    exact ⟨dest,body,locals⟩
  · rintro ⟨dest,body,locals⟩
    exact ⟨dest,z,body,TemporalWorld.trace_iff.mpr (close_iff.mpr ⟨locals,rfl⟩)⟩

theorem execution_iff : Executes strict m f w e loc cs z ↔ Run strict m f w e loc cs z := by
  induction cs generalizing w e loc with
  | nil =>
    rw [script_iff]
    constructor
    · rintro ⟨_,steps,valid⟩
      cases TemporalWorld.trace_iff.mp steps
      exact .done valid
    · intro run
      cases run with
      | done ok => exact ⟨_,TemporalWorld.trace_iff.mpr .done,ok⟩
  | cons item cs ih =>
    rw [script_iff]
    constructor
    · rintro ⟨dest,run,valid⟩
      rw [Segment,compile,TemporalWorld.bind_iff] at run
      obtain ⟨_,_,one,rest⟩ := run
      have h := instruction_iff.mp (TemporalWorld.trace_iff.mp one)
      cases item with
      | bind =>
        obtain ⟨fresh,_,_,made,bound,rfl⟩ := h
        exact .bind fresh made bound (ih.mp (script_iff.mpr ⟨dest,rest,valid⟩))
      | assertFields =>
        obtain ⟨_,reserved,called,rfl⟩ := h
        exact .query reserved called (ih.mp (script_iff.mpr ⟨dest,rest,valid⟩))
    · intro run
      cases run with
      | bind fresh made bound more =>
        obtain ⟨dest,rest,valid⟩ := script_iff.mp (ih.mpr more)
        refine ⟨dest,?_,valid⟩
        rw [Segment,compile,TemporalWorld.bind_iff]
        exact ⟨_,_,TemporalWorld.trace_iff.mpr
          (instruction_iff.mpr ⟨fresh,_,_,made,bound,rfl⟩),rest⟩
      | query reserved called more =>
        obtain ⟨dest,rest,valid⟩ := script_iff.mp (ih.mpr more)
        refine ⟨dest,?_,valid⟩
        rw [Segment,compile,TemporalWorld.bind_iff]
        exact ⟨_,_,TemporalWorld.trace_iff.mpr
          (instruction_iff.mpr ⟨_,reserved,called,rfl⟩),rest⟩

theorem chain :
    Run strict m f w e loc (cs ++ more) z ↔
      ∃ next mid, Segment strict m f (e,loc) cs w next mid ∧
        Run strict m f mid next.1 next.2 more z := by
  rw [← execution_iff,script_iff]
  constructor
  · rintro ⟨_,run,ok⟩
    obtain ⟨next,mid,left,right⟩ := append.mp run
    exact ⟨next,mid,left,execution_iff.mp (script_iff.mpr ⟨_,right,ok⟩)⟩
  · rintro ⟨_,_,left,right⟩
    obtain ⟨_,run,ok⟩ := script_iff.mp (execution_iff.mpr right)
    exact ⟨_,append.mpr ⟨_,_,left,run⟩,ok⟩

def evaluate (strict : Bool) (m : Host) (f : Family) (w : World S) (e : Env)
    (loc : Locations) (cs : List Command) :=
  TemporalPlans.evaluate (scriptPlan strict m f (e,loc) cs) w

theorem computed :
    evaluate strict m f w e loc cs = some ((),z) ↔ Run strict m f w e loc cs z :=
  TemporalPlans.computed.symm.trans execution_iff

theorem unique (first : Run strict m f w e loc cs t)
    (second : Run strict m f w e loc cs z) : t = z :=
  (TemporalWorld.unique (execution_iff.mpr first) (execution_iff.mpr second)).2

end JsProof.Test262.TemporalShiftSeriesComposition
