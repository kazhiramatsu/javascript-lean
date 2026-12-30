import Test262TemporalShiftSeriesBindings

/-!
Distinguish the evaluation of a branded operand, a string argument
and an ordinary record. Each successful ToTemporalDuration allocates a
fresh copy and subtraction allocates its negation.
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
open TemporalDurationString (reserve)
variable {loc : Locations} {name : String} {val : V}

inductive ArgumentStep (strict : Bool) (m : Host) (w : World S) (e : Env) (loc : Locations) :
    Operand → V → Duration → World S → Prop where
  | branded {b : Base} {i : ObjectId} {d : Duration} {t : World S} :
      ValueOf strict m w e loc b (.duration d) i t → Stored m.base t i (.duration d) →
      ArgumentStep strict m w e loc (.object b) (.object i) d t
  | text {s : Text} {d : Duration} :
      DurationLiteral.Parsed s d → d.valid = true →
      ArgumentStep strict m w e loc (.span s) (.primitive (.text s)) d w
  | ordinary {xs : Bag} {d : Duration} {j : ObjectId} {t : World S} :
      Prepared m xs durationKeys w t j → Contents xs d →
      ArgumentStep strict m w e loc (.record xs) (.object j) d t

theorem argument (strict : Bool) (ctx : Context m f w) (locals : Locals m w e loc)
    (ok : arg.eval f e = some d) :
    ∃ val t, ArgumentStep strict m w e loc arg val d t ∧ w.extendsHeap t := by
  cases arg with
  | object b =>
    rw [Operand.eval] at ok
    obtain ⟨x,hit,ok⟩ := Assign.bind_some_iff.mp ok
    cases x <;> try cases ok
    obtain ⟨j,t,expr,held,ext⟩ := evaluate strict ctx locals hit
    exact ⟨_,_,.branded expr held,ext⟩
  | span s =>
    have data := parsed (text := s) ok
    exact ⟨_,_,.text data.1 data.2,World.unchanged _⟩
  | record xs =>
    have data := contents (xs := xs) ok
    obtain ⟨j,t,made⟩ := prepare ctx.clean data.scan
    exact ⟨_,_,.ordinary made data,made.extension⟩

def Converted (r : Realm) (sub : Bool) (w : World S) (d : Duration) (t : World S) :=
  ∃ i u, TemporalTypes.CreatedDuration r w d i u ∧ TemporalDefault.Signed r u d sub t

theorem convert (r : Realm) (w : World S) (ok : negatable sub d = true) :
    ∃ t, Converted r sub w d t ∧ w.extendsHeap t := by
  rw [negatable,Bool.and_eq_true] at ok
  obtain ⟨i,u,made,wu⟩ := TemporalTypes.createDuration r w ok.1
  have valid : sub = true → (negateDuration d).valid = true := by
    intro eq
    have h := ok.2
    rw [eq] at h
    exact h
  obtain ⟨t,signed,ut⟩ := TemporalDefault.make_signed r u valid
  exact ⟨_,⟨_,_,made,signed⟩,World.append wu ut⟩

end JsProof.Test262.TemporalShiftSeries
