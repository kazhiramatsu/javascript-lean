import FlowTemporalShiftSeriesRealm

/-!
Inline values run the complete constructor path. A local reference reads the
nearest environment entry and checks the live object at its saved location.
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

def initial (strict : Bool) (m : Host) (a : Init) : Code S (Payload × ObjectId) :=
  seq (resolve strict m a) <| seq (api m a.family) <|
    (input m a).bind fun x =>
      seq (ensure (decide (x.family = a.family))) <|
        (make m.base x).bind fun i => .done (x,i)

theorem init_iff :
    Flow.Runs sys (initial strict m a) w (x,i) t ↔ Created strict m w a x i t := by
  rw [initial,seq_iff]
  constructor
  · rintro ⟨_,found,rest⟩
    obtain ⟨path,rfl⟩ := path_iff.mp found
    obtain ⟨_,checked,rest⟩ := seq_iff.mp rest
    obtain ⟨callable,rfl⟩ := api_iff.mp checked
    obtain ⟨_,_,read,body⟩ := Flow.Runs.bind_iff.mp rest
    have given := input_iff.mp read
    rw [test_step,decide_eq_true_eq,Flow.Runs.bind_iff] at body
    obtain ⟨family,_,_,made,done⟩ := body
    cases done
    have obj := make_iff.mp made
    exact ⟨path,callable,⟨_,given,obj⟩,family,TemporalDurationString.stored obj.created,
      World.append (input_extends given) obj.created.2.2.2.2.2.2⟩
  · intro ok
    obtain ⟨u,read,obj⟩ := ok.arguments
    exact ⟨_,path_iff.mpr ⟨ok.lookup,rfl⟩,seq_iff.mpr ⟨_,api_iff.mpr ⟨ok.callable,rfl⟩,
      Flow.Runs.bind_iff.mpr ⟨_,_,input_iff.mpr read,test_step.mpr
        ⟨decide_eq_true ok.family,Flow.Runs.bind_iff.mpr ⟨_,_,make_iff.mpr obj,.done⟩⟩⟩⟩⟩

def resolveBase (strict : Bool) (m : Host) (e : Env) (loc : Locations) :
    Base → Code S (Payload × ObjectId)
  | .variableRef n => (pick (TemporalDurationString.lookup e n)).bind fun x =>
      seq (stored m.base (loc n) x) (.done (x,loc n))
  | .inlineValue a => initial strict m a

theorem base_iff :
    Flow.Runs sys (resolveBase strict m e loc b) w (x,i) t ↔
      ValueOf strict m w e loc b x i t := by
  cases b with
  | variableRef n =>
    rw [resolveBase,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨_,_,read,rest⟩
      obtain ⟨hit,rfl⟩ := pick_iff.mp read
      obtain ⟨_,seen,done⟩ := seq_iff.mp rest
      obtain ⟨held,rfl⟩ := stored_iff.mp seen
      cases done
      exact .localRef hit held
    · intro h
      cases h with
      | localRef hit held =>
        exact ⟨_,_,pick_iff.mpr ⟨hit,rfl⟩,seq_iff.mpr ⟨_,stored_iff.mpr ⟨held,rfl⟩,.done⟩⟩
  | inlineValue a =>
    rw [resolveBase,init_iff]
    exact ⟨.inlineValue,fun h => by cases h;assumption⟩

theorem base_state (v : ValueOf strict m w e loc b x i t) :
    w.extendsHeap t ∧ Stored m.base t i x := by
  cases v with
  | localRef _ held => exact ⟨World.unchanged _,held⟩
  | inlineValue init => exact ⟨init.ext,init.held⟩

end JsProof.Test262.TemporalShiftSeriesComposition
