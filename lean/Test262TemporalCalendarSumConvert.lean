import Test262TemporalCalendarSumBindings

/-!
Separate argument expression evaluation from conversion. Copy a branded instance, read all duration fields on a bag, or parse an ISO duration. Subtraction allocates the sign-reversed instance after conversion.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarSum
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.CalendarSum (reason Excluded excluded)
open Resolution (save Saved)
open TemporalDurationExcess (action signs adjust Sign)
open TemporalInvalid (Realm Live MemberLookup Enters Caught)
open TemporalDurationString (Stored Make make_duration)
open TemporalTypes (Bag Part Clean durationKeys duration)
open TemporalBuiltin (ValueSlot Resolved resolved)
open GeneratorMeta (V key ascii)
variable {S : Type} {w t u v z : World S} {i j k : ObjectId}
  {sub strict : Bool} {a b c d : Duration} {r : Realm} {xs : Locals} {ids : Ids} {name : String} {ns : List Int} {text : Text}

inductive Argument where
  | localId (name : String)
  | record (field : Part) (number : Int)
  | iso (s : Text)
  deriving Lean.ToExpr

def bag (field : Part) (n : Int) : Bag := [(field,.int n)]

def Argument.read (xs : Locals) : Argument → Option Duration
  | .localId name => lookup name xs
  | .iso s => DurationLiteral.parse s
  | .record f n => some (duration (bag f n))

def Argument.allowed (sub : Bool) : Argument → Bool
  | .record f n => (Literal.integer n).safe && TemporalTypes.validDuration (bag f n) sub
  | _ => true

inductive Prepared (r : Realm) (w : World S) (ids : Ids) : Argument → V → World S → Prop where
  | localId {name : String} {i : ObjectId} : ids name = some i → Prepared r w ids (.localId name) (.object i) w
  | iso {s} : Prepared r w ids (.iso s) (.primitive (.text s)) w
  | record {f n} {i : ObjectId} {t : World S} : (Literal.integer n).Exact → TemporalTypes.Made r w (bag f n) i t →
      Prepared r w ids (.record f n) (.object i) t

inductive Converted (r : Realm) (w : World S) (sub : Bool) :
    Argument → V → Duration → World S → Prop where
  | localId {name : String} {i : ObjectId} {d : Duration} {t : World S} : TemporalDurationExcess.Convert r w i d sub t →
      Converted r w sub (.localId name) (.object i) d t
  | iso {s} {d : Duration} {i : ObjectId} {u t : World S} : DurationLiteral.Parsed s d → Make r w (.duration d) i u → Sign r d u sub t →
      Converted r w sub (.iso s) (.primitive (.text s)) d t
  | record {f n} {i : ObjectId} {t : World S} : TemporalTypes.ToDuration r w (bag f n) i sub t →
      Converted r w sub (.record f n) (.object i) (duration (bag f n)) t

theorem stringInput (w : World S) (r : Realm)
    (read : DurationLiteral.parse text = some d) (ok : save d = some d)
    (sign : signs sub d = true) :
    ∃ t, Converted r w sub (.iso text) (.primitive (.text text)) d t ∧ w.extendsHeap t := by
  have parsed := DurationLiteral.parsed read
  obtain ⟨_,u,made,_,wu⟩ := make_duration r w (Resolution.saved ok).output
  cases sub with
  | false => exact ⟨_,.iso parsed made .retain,wu⟩
  | true =>
    unfold signs at sign
    dsimp only at sign
    have saved := Resolution.saved (of_decide_eq_true sign).1
    obtain ⟨_,t,rev,_,ut⟩ := make_duration r u saved.output
    exact ⟨_,.iso parsed made (.reverse rev),World.append wu ut⟩

variable {q : Argument}

theorem convert (h : Home r sub w) (locals : LiveBindings r w xs ids)
    (read : q.read xs = some d) (allowed : q.allowed sub = true)
    (ok : save d = some d) (sign : signs sub d = true) :
    ∃ x u v, Prepared r w ids q x u ∧ w.extendsHeap u ∧
      Converted r u sub q x d v ∧ u.extendsHeap v := by
  cases q with
  | localId name =>
    obtain ⟨i,hit,slot⟩ := locals name d read
    obtain ⟨t,step,wt⟩ := TemporalDurationExcess.convert slot sign
    exact ⟨_,_,_,.localId hit,World.unchanged _,.localId step,wt⟩
  | iso s =>
    obtain ⟨t,step,wt⟩ := stringInput w r (text := s) read ok sign
    exact ⟨_,_,_,.iso,World.unchanged _,step,wt⟩
  | record f n =>
    rw [Argument.read] at read
    cases read
    rw [Argument.allowed,Bool.and_eq_true] at allowed
    obtain ⟨i,u,made,obj,wu⟩ := TemporalTypes.made r w (bag f n)
    obtain ⟨v,step,uv⟩ := TemporalTypes.toDuration obj (h.keep wu).clean allowed.2
    exact ⟨_,_,_,.record (Literal.exact_value allowed.1) made,wu,.record step,uv⟩

end JsProof.Test262.TemporalCalendarSum
