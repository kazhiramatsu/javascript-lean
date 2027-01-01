import FlowTemporalTextConvert

/-!
Ordinary assertions compare the particular observation requested by the
script. A helper additionally checks that its arguments are safely
representable before matching the fields of the concrete result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTextComposition
open Objects Objects.Temporal TemporalText
open GeneratorMeta (V num)
open TemporalInvalid (Site Live Ready)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff slot)
open IntrinsicOwn (Reads)
open Flow (Runs)
variable {S : Type} {w t u z : World S} {r : TemporalInvalid.Realm} {strict helpers : Bool}
  {p : TemporalText.Program} {sys : Machine S} {i a : ObjectId} {f : Family}
  {e : TemporalText.Example} {v : ISO.Reading} {b : Option ISO.Reading} {out : Answers}

open Values (Text)
open TemporalInvalidComposition (test_step)
variable {x : Expect} {answer : ISO.Result} {zone : Option Text}

def assertion (zone : Option Text) (x : Expect) (answer : ISO.Result) : Code S Unit :=
  match x,answer with
  | .helper fn xs,.value v =>
    seq (ensure (xs.all TemporalConstruct.Literal.safe))
      (ensure (decide (TemporalHelpers.observe v.payload = some (fn,xs))))
  | _,_ => ensure (matchesAnswer zone x answer)

theorem assertion_iff : Runs sys (assertion zone x answer) w () t ↔
    matchesAnswer zone x answer = true ∧ w = t := by
  cases x <;> cases answer <;> try exact ensure_iff
  rw [assertion,test_step,ensure_iff,matchesAnswer,TemporalHelpers.check,
    Bool.and_eq_true,and_assoc]

def second (zone : Option Text) : Option Expect → Option ISO.Result → Code S Unit
  | some x,some a => assertion zone x a
  | none,none => .done ()
  | _,_ => .blocked "second assertion does not match the result count"

theorem second_iff {q : Option Expect} {o : Option ISO.Result} :
    Runs sys (second zone q o) w () t ↔
      (match q,o with
       | some x,some a => matchesAnswer zone x a
       | none,none => true
       | _,_ => false) = true ∧ w = t := by
  cases q <;> cases o
  · exact ⟨(fun run => by cases run; exact ⟨rfl,rfl⟩),fun ⟨_,h⟩ => by cases h; exact .done⟩
  · exact ⟨(fun bad => by cases bad),fun bad => by cases bad.1⟩
  · exact ⟨(fun bad => by cases bad),fun bad => by cases bad.1⟩
  · exact assertion_iff

def assertResults (p : TemporalText.Program) (e : TemporalText.Example) (out : Answers) :
    Code S Unit :=
  seq (assertion e.zone p.first out.first) (second e.zone p.second out.second)

theorem results_iff : Runs sys (assertResults p e out) w () t ↔ observed p e out = true ∧ w = t := by
  rw [assertResults,seq_iff,observed,Bool.and_eq_true]
  constructor
  · rintro ⟨_,one,two⟩
    obtain ⟨ok,rfl⟩ := assertion_iff.mp one
    obtain ⟨also,eq⟩ := second_iff.mp two
    exact ⟨⟨ok,also⟩,eq⟩
  · rintro ⟨⟨ok,also⟩,rfl⟩
    exact ⟨_,assertion_iff.mpr ⟨ok,rfl⟩,second_iff.mpr ⟨also,rfl⟩⟩

end JsProof.Test262.TemporalTextComposition
