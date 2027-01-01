import FlowTemporalShiftSeriesLocals

/-!
Composition carries both environments. A result reserved by an assertion
cannot be read as a duration later. Only the final program boundary runs the
check over all remaining locals.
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

abbrev Bindings := Env × Locations
variable {item : Command} {cs more : List Command} {state dest : Bindings}

def instruction (strict : Bool) (m : Host) (f : Family) (e : Env) (loc : Locations) :
    Command → Code S Bindings
  | .bind name init =>
    seq (ensure (fresh e name)) <| (initial strict m init).bind fun pair =>
      seq (bindName strict name pair.2) (.done ((name,some pair.1)::e,put loc name pair.2))
  | .assertFields q => (pick (reserve e q.result)).bind fun next =>
      seq (invoke strict m f e loc q) (.done (next,loc))

def Action (strict : Bool) (m : Host) (f : Family) (e : Env) (loc : Locations)
    (w t : World S) (dest : Bindings) : Command → Prop
  | .bind name init => fresh e name = true ∧
      ∃ x i, Created strict m w init x i t ∧ Bound strict name (.object i) ∧
        ((name,some x)::e,put loc name i) = dest
  | .assertFields q => ∃ next, reserve e q.result = some next ∧
      Invoked strict m f e loc q w t ∧ (next,loc) = dest

theorem instruction_iff :
    Flow.Runs sys (instruction strict m f e loc item) w dest t ↔
      Action strict m f e loc w t dest item := by
  cases item with
  | bind name init =>
    rw [instruction,test_step,Flow.Runs.bind_iff,Action]
    refine and_congr_right' ⟨?_,?_⟩
    · rintro ⟨⟨x,i⟩,_,read,tail⟩
      obtain ⟨_,saved,done⟩ := seq_iff.mp tail
      obtain ⟨binding,rfl⟩ := bind_iff.mp saved
      cases done
      exact ⟨_,_,init_iff.mp read,binding,rfl⟩
    · rintro ⟨x,i,made,binding,rfl⟩
      exact ⟨(x,i),_,init_iff.mpr made,seq_iff.mpr ⟨_,bind_iff.mpr ⟨binding,rfl⟩,.done⟩⟩
  | assertFields q =>
    rw [instruction,Flow.Runs.bind_iff,Action]
    constructor
    · rintro ⟨_,_,read,tail⟩
      obtain ⟨hit,rfl⟩ := pick_iff.mp read
      obtain ⟨_,call,done⟩ := seq_iff.mp tail
      cases done
      exact ⟨_,hit,invoke_iff.mp call,rfl⟩
    · rintro ⟨_,hit,call,rfl⟩
      exact ⟨_,_,pick_iff.mpr ⟨hit,rfl⟩,seq_iff.mpr ⟨_,invoke_iff.mpr call,.done⟩⟩

def compile (strict : Bool) (m : Host) (f : Family) (state : Bindings) :
    List Command → Code S Bindings
  | [] => .done state
  | item::tail => (instruction strict m f state.1 state.2 item).bind fun next =>
      compile strict m f next tail

def Segment (strict : Bool) (m : Host) (f : Family) (state : Bindings)
    (cs : List Command) (w : World S) (dest : Bindings) (t : World S) : Prop :=
  TemporalWorld.Trace (compile strict m f state cs) w dest t

theorem append : Segment strict m f state (cs ++ more) w dest t ↔
    ∃ next mid, Segment strict m f state cs w next mid ∧ Segment strict m f next more mid dest t := by
  induction cs generalizing w state with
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
      obtain ⟨next,mid,steps,tail⟩ := ih.mp rest
      exact ⟨next,mid,TemporalWorld.bind_iff.mpr ⟨_,_,one,steps⟩,tail⟩
    · rintro ⟨next,mid,left,right⟩
      rw [Segment,compile,TemporalWorld.bind_iff] at left
      obtain ⟨_,_,one,more⟩ := left
      exact ⟨_,_,one,ih.mpr ⟨_,_,more,right⟩⟩

end JsProof.Test262.TemporalShiftSeriesComposition
