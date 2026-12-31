import ObjectTemporalAnchorRequiredChoice
import Test262TemporalRelativeType
import Test262TemporalRoundUnitsBag

/-!
Resolve all five Duration.round options in the call heap. String inputs enter the method before allocating an isolated object. Object inputs allocate first and may consult the ordinary prototype.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalAnchorRequired
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm)
open TemporalTypes (TypeErrorInfo)
open TemporalRelativeReject (Action Method)
open TemporalRelativeCalendar (Scope)
open TemporalRelativeType (point duration Context)
open TemporalRound (Held)
open TemporalPrecision (Pristine Bag Seen)
open AnchorRequired (Form Failure)
open GeneratorMeta (V key ascii)
open Options (Measure)
variable {S : Type} {w t z : World S} {i j fn : ObjectId} {r : Realm} {e : TypeErrorInfo}
  {strict : Bool} {d : Duration} {x : Text} {q : AnchorRequired.Input}

abbrev Request := AnchorRequired.Input

def large (x : Text) : Bag := .literal [(.largestUnit,.primitive (.text x))]

def bag (q : Request) : Bag :=
  match q.form with
  | .high => large q.name
  | .low _ => TemporalRoundUnits.option q.name

/-- The properties read by GetTemporalRelativeToOption are absent for both
    the null-prototype shorthand and the ordinary literal in this grammar. -/
structure Walk (w : World S) (j : ObjectId) (q : Request) : Prop where
  largest : Seen w j (bag q) .largestUnit
  upper : (bag q).lookup .largestUnit =
    match q.form with
    | .high => .primitive (.text q.name)
    | .low _ => .undef
  anchor : Seen w j (bag q) .relativeTo
  missing : (bag q).lookup .relativeTo = .undef
  step : Seen w j (bag q) .roundingIncrement
  one : (bag q).lookup .roundingIncrement = .undef
  mode : Seen w j (bag q) .roundingMode
  half : (bag q).lookup .roundingMode = .undef
  smallest : Seen w j (bag q) .smallestUnit
  lower : (bag q).lookup .smallestUnit =
    match q.form with
    | .high => .undef
    | .low _ => .primitive (.text q.name)

def Argument (r : Realm) (fn : ObjectId) (d : Duration) (i : ObjectId)
    (q : Request) (w : World S) (j : ObjectId) (t : World S) : Prop :=
  match q.form with
  | .high => TemporalRoundUnits.Added w ((large q.name).object r fn) j t ∧
      TemporalInvalid.Enters Method.round.site t i [.object j]
  | .low short => TemporalRoundUnits.Argument r fn (point d) i q.name w short j t

theorem walkSmall {short : Bool} (clean : Pristine r fn t)
    (a : TemporalRoundUnits.Argument r fn (point d) i x w short j t)
    (read : TemporalRoundUnits.Reads t j x) : Walk t j ⟨.low short,x⟩ := by
  refine ⟨?_,rfl,?_,rfl,read.increment,rfl,read.mode,rfl,read.unit,rfl⟩
  all_goals
    cases a with
    | literal added _ => exact TemporalPrecision.visible clean added.held _
    | shorthand _ added =>
      intro calls
      exact ⟨_,Search.missing added.held rfl rfl,Objects.Read.absent⟩

theorem prepare (clean : Pristine r fn w) (h : Held r w (point d) i) (q : Request) :
    ∃ j t, Argument r fn d i q w j t ∧ Walk t j q ∧ w.extendsHeap t := by
  obtain ⟨f,x⟩ := q
  cases f with
  | high =>
    obtain ⟨fresh,node,blank,ext⟩ := World.push_state w ((large x).object r fn) none
    have seen := TemporalPrecision.visible (clean.more ext) node
    refine ⟨_,_,?_,⟨seen _,rfl,seen _,rfl,seen _,rfl,seen _,rfl,seen _,rfl⟩,ext⟩
    exact ⟨⟨fresh,⟨rfl,rfl⟩,node,blank⟩,TemporalInvalid.enters (h.more ext).ready _⟩
  | low short =>
    obtain ⟨j,t,a,read,ext⟩ := TemporalRoundUnits.prepare short clean h x
    exact ⟨j,t,a,walkSmall (clean.more ext) a read,ext⟩

end JsProof.Test262.TemporalAnchorRequired
