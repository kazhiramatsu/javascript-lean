import Test262TemporalDurationStringObserve

/-!
Duration.compare converts its operands from left to right. One is a
primitive string. The other already carries a duration slot and is
copied without property reads. The identical-field branch returns
positive zero even when the duration has calendar components.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationString
open Objects Objects.Temporal
open Values (Text Number)
open GeneratorMeta (ascii key V)
open TemporalInvalid (Realm Site Live Ready Op)
open TemporalConstruct (Input Literal)
open TemporalHelpers (Helper)


inductive Converted (r : Realm) (x : V) (d : Duration) (w : World S) :
    ObjectId → World S → Prop where
  | string {text id t} : x = .primitive (.text text) → DurationLiteral.Parsed text d →
      Make r w (.duration d) id t → Converted r x d w id t
  | copy {a id t} : x = .object a → Stored r w a (.duration d) →
      Make r w (.duration d) id t → Converted r x d w id t

def Left (first : Bool) (x y : V) := if first then x else y

def Compared (r : Realm) (first : Bool) (x y : V) (d : Duration) (w t : World S) :=
  ∃ i j u, Converted r (Left first x y) d w i u ∧ Converted r (Left first y x) d u j t ∧
    Stored r t i (.duration d) ∧ Stored r t j (.duration d) ∧ i ≠ j

section
variable {S : Type} {r : Realm} {w t u : World S} {s : Site}
  {i j : ObjectId} {x y : Payload} {d : Duration} {name : String}
  {e : Env} {q : Call} {a : Argument} {out : Result} {strict : Bool}

theorem compared (first : Bool) {text} (prepared : Stored r w i (.duration d))
    (parsed : DurationLiteral.Parsed text d) :
    ∃ t, Compared r first (.primitive (.text text)) (.object i) d w t ∧ w.extendsHeap t := by
  obtain ⟨a,u,one,seen,ext⟩ := make_duration r w prepared.valid
  obtain ⟨b,t,two,there,more⟩ := make_duration r u prepared.valid
  have fresh : a ≠ b := by
    intro eq
    have not_yet := two.created.2.1
    rw [← eq,seen.node] at not_yet
    cases not_yet
  refine ⟨t,⟨a,b,u,?_,?_,seen.keep more,there,fresh⟩,World.append ext more⟩
  · cases first
    · exact .copy rfl prepared one
    · exact .string rfl parsed one
  · cases first
    · exact .string rfl parsed two
    · exact .copy rfl (prepared.keep ext) two

end

inductive Invocation (r : Realm) (s : Site) (e : Env) (a : Argument) (d : Duration)
    (w : World S) : Call → Result → V → World S → Prop where
  | fromString {j t} : s.family = .duration →
      Converted r (.primitive (.text a.value)) d w j t →
      Invocation r s e a d w .fromString (.object (.duration d)) (.object j) t
  | compare {name first i t} : s.family = .duration → lookup e name = some (.duration d) →
      Stored r w i (.duration d) → Compared r first (.primitive (.text a.value)) (.object i) d w t →
      Invocation r s e a d w (.compare name first) .zero (.primitive (.number .posZero)) t
  | arithmetic {name sub i x j u y k t} : lookup e name = some x →
      Stored r w i x → TemporalInvalid.MemberLookup r s w i →
      TemporalInvalid.Enters s w i [.primitive (.text a.value)] →
      Converted r (.primitive (.text a.value)) d w j u →
      DurationTime.Shift sub d x y → Make r u y k t →
      Invocation r s e a d w (.arithmetic name sub) (.object y) (.object k) t

end JsProof.Test262.TemporalDurationString
