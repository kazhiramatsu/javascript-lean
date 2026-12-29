import Test262TemporalDefaultDuration

/-!
Prototype lookup and slot checks take the original receiver.
Object literal creation in the argument list is separate from
the earlier evaluation of bound arguments. A second call cannot
observe a reused literal.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDefault
open Objects Objects.Temporal Objects.Temporal.Constrain
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalTypes (Part Stored Clean)
open TemporalConstruct (Input Literal)
open Values (Number Text)

open TemporalTypes (Access order)
variable {S : Type} {w t : World S} {r : Realm} {i j : ObjectId}
  {s : Source} {arg : Option Parts} {v : Payload}

theorem Env.branded (env : Env r s w i j) (member : s.site.op.proto = true) :
    Ready r w s.site.family i := by
  have first := env.first
  cases s with
  | factory => cases member
  | update | change =>
    obtain ⟨_,_,_,ready⟩ := first
    exact ready

def Resolved (r : Realm) (s : Source) (w : World S) (i : ObjectId) :=
  s.site.op.proto = true → TemporalInvalid.MemberLookup r s.site w i ∧
    ∀ (t : World S), w.extendsHeap t → ∀ args, TemporalInvalid.Enters s.site t i args

theorem Env.resolved (env : Env r s w i j) : Resolved r s w i := by
  intro h
  have brand := env.branded h
  exact ⟨brand.method env.live h,fun _ e args => TemporalInvalid.enters (brand.preserved e) args⟩

inductive Prepared (r : Realm) (w : World S) (i j : ObjectId) :
    Source → Option Parts → ObjectId → World S → Prop where
  | factory {f xs} : Stored r xs j w → Access w j xs (order false f) .proceed →
      Prepared r w i j (.factory f xs) none j w
  | bound {x : Fixture} {xs v} : w.internal i = some v → x.input.evaluate = some v →
      Stored r xs j w → Access w j xs (order true x.input.family) .proceed →
      Prepared r w i j (.update x (some xs)) none j w
  | literal {x : Fixture} {xs v k t} : w.internal i = some v → x.input.evaluate = some v →
      TemporalTypes.Made r w xs k t → Stored r xs k t →
      Access t k xs (order true x.input.family) .proceed →
      Prepared r w i j (.update x none) (some xs) k t
  | amount {x : Fixture} {amt sub v d t} : w.internal i = some v →
      x.input.evaluate = some v → Converted r w j sub amt d t →
      Prepared r w i j (.change x sub amt) none j t

theorem prepared (env : Env r s w i j) (done : Computed v arg s) :
    ∃ k t, Prepared r w i j s arg k t ∧ w.extendsHeap t := by
  cases done with
  | @factory f xs ok =>
    have store : Stored r xs j w := env.other
    exact ⟨_,_,.factory store (TemporalTypes.access store env.clean ok.scan),World.unchanged _⟩
  | @update x _ bound xs value a chosen hit _ ok =>
    have receiver : Slot r w i (some (.instanceOf x.input)) := env.first
    have data := (receiver.value hit).1
    cases bound <;> cases arg <;> cases chosen
    · obtain ⟨k,t,made,stored,wt⟩ := TemporalTypes.made r w xs
      exact ⟨_,_,.literal data hit made stored
        (TemporalTypes.access stored (env.clean.preserved wt) ok.scan),wt⟩
    · have stored : Stored r xs j w := env.other
      exact ⟨_,_,.bound data hit stored (TemporalTypes.access stored env.clean ok.scan),
        World.unchanged _⟩
  | @change x _ _ _ _ hit mat _ =>
    have receiver : Slot r w i (some (.instanceOf x.input)) := env.first
    obtain ⟨_,converted,wt⟩ := convert env.other env.clean mat
    exact ⟨_,_,.amount (receiver.value hit).1 hit converted,wt⟩

end JsProof.Test262.TemporalDefault
