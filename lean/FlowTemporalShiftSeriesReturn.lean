import FlowTemporalShiftSeriesArgument

/-!
Bind an optional result, verify retained receiver and result slots, and
observe the newly allocated object through the selected helper.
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

variable {output : Option String} {helper : Helper} {fields : List Literal}

def bindName (strict : Bool) (name : String) (i : ObjectId) : Code S Unit :=
  TemporalWorld.binding strict {} name i

theorem bind_iff :
    Flow.Runs sys (bindName strict name i) w () t ↔ Bound strict name (.object i) ∧ w = t := by
  rw [bindName,TemporalWorld.binding_iff]
  exact and_congr_left' ⟨fun _ => bound _ _ _,fun _ => TemporalBuiltin.bound _ _ _⟩

def register (strict : Bool) (output : Option String) (i : ObjectId) : Code S Unit :=
  match output with
  | none => .done ()
  | some name => bindName strict name i

theorem registered_iff : Flow.Runs sys (register strict output i) w () t ↔
    ResultBound strict output i ∧ w = t := by
  cases output with
  | none =>
    rw [register,Flow.Runs.done_iff,and_iff_right rfl]
    exact (and_iff_right (fun _ h => (by cases h))).symm
  | some name =>
    rw [register,bind_iff]
    exact and_congr_left' ⟨fun h n eq => by cases eq;exact h,fun h => h name rfl⟩

def verify (x : Payload) (helper : Helper) (fields : List Literal) : Code S Unit :=
  seq (ensure (fields.all TemporalAccessorComposition.precise)) <|
    ensure (decide (TemporalHelpers.observe x = some (helper,fields)))

theorem verify_iff :
    Flow.Runs sys (verify x helper fields) w () t ↔
      TemporalHelpers.Matches x helper fields ∧ w = t := by
  rw [verify,test_step,TemporalAccessorComposition.exact_args,ensure_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨exact,seen,eq⟩
    obtain ⟨family,arity⟩ := TemporalHelpers.observed seen
    exact ⟨⟨family,arity,exact,seen⟩,eq⟩
  · exact fun ⟨ok,eq⟩ => ⟨ok.exactNumbers,ok.fields,eq⟩

def deliver (strict : Bool) (r : Realm) (q : Query)
    (i : ObjectId) (x y : Payload) : Code S ObjectId :=
  (make r y).bind fun j =>
    seq (ensure (decide (i ≠ j))) <|
      seq (stored r i x) <| seq (stored r j y) <|
        seq (register strict q.result j) <| seq (verify y q.fn q.expected) (.done j)

structure Delivered (strict : Bool) (r : Realm) (q : Query)
    (i j : ObjectId) (x y : Payload) (w z : World S) : Prop where
  made : Make r w y j z
  fresh : i ≠ j
  source : Stored r z i x
  output : Stored r z j y
  binding : ResultBound strict q.result j
  fields : TemporalHelpers.Matches y q.fn q.expected

theorem deliver_iff :
    Flow.Runs sys (deliver strict r q i x y) w j z ↔ Delivered strict r q i j x y w z := by
  rw [deliver,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨j,_,made,tail⟩
    rw [test_step,decide_eq_true_eq,seq_iff] at tail
    obtain ⟨fresh,_,left,tail⟩ := tail
    obtain ⟨source,rfl⟩ := stored_iff.mp left
    obtain ⟨_,right,tail⟩ := seq_iff.mp tail
    obtain ⟨output,rfl⟩ := stored_iff.mp right
    obtain ⟨_,binding,tail⟩ := seq_iff.mp tail
    obtain ⟨bound,rfl⟩ := registered_iff.mp binding
    obtain ⟨_,seen,done⟩ := seq_iff.mp tail
    obtain ⟨fields,rfl⟩ := verify_iff.mp seen
    cases done
    exact ⟨make_iff.mp made,fresh,source,output,bound,fields⟩
  · intro h
    exact ⟨_,_,make_iff.mpr h.made,test_step.mpr ⟨decide_eq_true h.fresh,
      seq_iff.mpr ⟨_,stored_iff.mpr ⟨h.source,rfl⟩,seq_iff.mpr ⟨_,stored_iff.mpr ⟨h.output,rfl⟩,
        seq_iff.mpr ⟨_,registered_iff.mpr ⟨h.binding,rfl⟩,seq_iff.mpr
          ⟨_,verify_iff.mpr ⟨h.fields,rfl⟩,.done⟩⟩⟩⟩⟩⟩

end JsProof.Test262.TemporalShiftSeriesComposition
