import Test262TemporalShiftSeriesWitness

/-!
Convert in the order prescribed by the selected factory. Only recognized
duration fields participate in the value. A missing property and an
ignored extra key retain their distinct meanings on the ordinary object.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShiftSeries
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalLex (take Reader word string)
open TemporalInvalid (Live Site Realm)
open TemporalHelpers (Helper)
open TemporalTypes (Bag Part Clean Access duration durationKeys negateDuration)
open TemporalDurationString (Stored Make allocate fresh lookup Env)
open TemporalDurationTables (site Advanced step advanced)
open TemporalStringPrecision (Bound bound)
open GeneratorMeta (key ascii V)
variable {S : Type} {w t u z h : World S} {r : Realm} {e : Env} {g f : Family}
variable {x y : Payload} {a : Init} {d : Duration} {i j k l : ObjectId} {strict sub : Bool}
variable {b : Base} {arg : Operand} {q : Query} {p : Program} {xs : Bag} {text : Text}
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)
variable {m : Host}

structure Contents (xs : Bag) (d : Duration) : Prop where
  numbers : xs.all (fun pair => safe pair.2) = true
  unique : TemporalTypes.admissible (.minute :: .month :: durationKeys) xs = true
  recognized : ∃ k ∈ durationKeys, (TemporalTypes.lookup k xs).isSome = true
  scan : TemporalTypes.scan xs durationKeys = some .proceed
  fields : d = duration xs
  valid : d.valid = true

theorem found {ks : List Part}
    (h : ks.any (fun k => (TemporalTypes.lookup k xs).isSome) = true) :
    ∃ k ∈ ks, (TemporalTypes.lookup k xs).isSome = true := by
  induction ks with
  | nil => cases h
  | cons k ks ih =>
    rw [List.any_cons,Bool.or_eq_true] at h
    cases h with
    | inl head => exact ⟨_,.head _,head⟩
    | inr rest =>
      obtain ⟨n,atKey,known⟩ := ih rest
      exact ⟨n,.tail _ atKey,known⟩

theorem contents (h : record xs = some d) : Contents xs d := by
  unfold record at h
  split at h
  · rename_i ok
    cases h
    rw [exact,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      decide_eq_true_eq] at ok
    exact ⟨ok.1.1.1.1,ok.1.1.1.2,found ok.1.1.2,ok.1.2,rfl,ok.2⟩
  · cases h

theorem parsed (h : span text = some d) :
    DurationLiteral.Parsed text d ∧ d.valid = true := by
  obtain ⟨_,hit,h⟩ := Assign.bind_some_iff.mp h
  split at h
  · cases h
    exact ⟨DurationLiteral.parsed hit,by assumption⟩
  · cases h

structure Prepared (m : Host) (xs : Bag) (ks : List Part) (w t : World S) (j : ObjectId) : Prop where
  made : TemporalTypes.Made m.base w xs j t
  stored : TemporalTypes.Stored m.base xs j t
  reads : Access t j xs ks .proceed
  extension : w.extendsHeap t

theorem prepare (clean : Clean m.base w) {ks : List Part}
    (ok : TemporalTypes.scan xs ks = some .proceed) :
    ∃ j t, Prepared m xs ks w t j := by
  obtain ⟨j,t,made,stored,ext⟩ := TemporalTypes.made m.base w xs
  exact ⟨_,_,made,stored,TemporalTypes.access stored (clean.preserved ext) ok,ext⟩

inductive InputStep (m : Host) (w : World S) : Init → Payload → World S → Prop where
  | direct {source : TemporalAccessor.Source} {x : Payload} : TemporalAccessor.Converted source x → InputStep m w (.direct source) x w
  | span {s : Text} {d : Duration} : DurationLiteral.Parsed s d → d.valid = true →
      InputStep m w (.span s) (.duration d) w
  | duration {xs : Bag} {d : Duration} {j : ObjectId} {t : World S} : Prepared m xs durationKeys w t j → Contents xs d →
      InputStep m w (.fields .duration xs) (.duration d) t
  | civil {g : Family} {xs : Bag} {x : Payload} {j : ObjectId} {t : World S} : g ≠ .duration → Prepared m xs (TemporalTypes.order false g) w t j →
      TemporalDefault.Regulated g false xs TemporalDefault.initial x →
      InputStep m w (.fields g xs) x t

end JsProof.Test262.TemporalShiftSeries
