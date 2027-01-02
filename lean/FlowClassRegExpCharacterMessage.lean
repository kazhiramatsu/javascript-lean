import FlowClassRegExpCharacterModes
import FlowClassStringJoin

/-! Read length before resolving and calling Array.prototype.join with
    the same receiver. The empty array finishes with zero visit cost.
    Construct the message before checking the numeric assertion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCharacterClasses.EscapeFlow
open Objects EscapedClasses
open Values (Text)
open RegExpFold (Alphabet)
open JsProof.RegExp.Property (Block text Succeeds)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World)
open StringScripts.StringFlow (V Code)
open StringPatternValues (Table)
open StringPatternValues.ValueFlow (table table_iff)

open RegExpMatch.AccessFlow (load reads)
open StringCalls.ArgumentFlow (arrayMethods array_models)
open PrimitiveHome (key)
open Values (Number)

def fresh : Table × World :=
  (StringPatternValues.literal realm []).getD (⟨0,0⟩,realm)

theorem made : StringPatternValues.literal realm [] = some fresh := rfl

theorem fresh_valid : EmptyTest fresh.1 fresh.2 := by
  refine ⟨StringPatternValues.allocated made,get_iff.mpr rfl,get_iff.mpr rfl,?_⟩
  have hit := ArrayJoin.invoke_iff.mp (show ArrayJoin.invoke StringCalls.joinOps fresh.2
    (.object fresh.1.id) comma 0 = some (.normal [],fresh.2) from rfl)
  obtain ⟨n,ran,small⟩ := hit
  rw [Nat.eq_zero_of_le_zero small] at ran
  exact ran

def arguments (a : Table) : Code (V × Text) :=
  (load a.id Assign.lengthKey).bind fun v =>
    (load a.id (key "join")).bind fun fn =>
    if fn = .object 2 then
      (Flow.JoinSchedule.invoke arrayMethods (.object a.id) comma 0).bind fun
      | .normal suffix => .done (v,suffix)
      | _ => .blocked "unexpected abrupt join"
    else .blocked "unrecognized join method"

theorem provided {a t} (ok : EmptyTest a t) :
    Runs machine (arguments a) t (.primitive (.number (.ofNat 0)),[]) t := by
  obtain ⟨_,len,read,joined⟩ := ok
  have called := (Flow.JoinSchedule.invoke_iff array_models (.object a.id) comma 0).mpr
    (ArrayJoin.invoke_iff.mpr ⟨0,joined,Nat.le_refl _⟩)
  exact .bind (reads.mpr len) (.bind (reads.mpr read) (.bind called .done))

def assertLength (n : Nat) (msg : Text) (v : V) (suffix : Text) : Code Unit :=
  (expectTrue (Strings.allowed (msg ++ suffix))).bind fun _ =>
  match v with
  | .primitive (.number actual) => expectTrue (actual.sameValue (.ofNat n))
  | _ => .blocked "non-number array length"

theorem zero_iff (n : Nat) :
    (Number.ofNat 0).sameValue (Number.ofNat n) = true ↔ n = 0 := by
  rw [Number.sameValue_iff]
  constructor
  · intro same
    exact (Number.natural_zero_iff _).mp (by rw [← same]; rfl)
  rintro rfl
  rfl

def last (p : Program) (a : Table) : Code Unit :=
  (arguments a).bind fun pair => assertLength p.expected p.message pair.1 pair.2

theorem last_iff {p a h t} (ok : EmptyTest a h) :
    Runs machine (last p a) h () t ↔
      Text.Representable (p.message ++ []) ∧ p.expected = 0 ∧ t = h := by
  rw [last,Flow.Linear.runs_iff,sequence,Flow.Linear.runs_iff.mp (provided ok)]
  dsimp only [Option.bind_eq_bind,Option.bind_some,assertLength]
  rw [← Flow.Linear.runs_iff,((Confirms.test ..).conj (Confirms.test ..)).run]
  rw [Bool.and_eq_true_iff,zero_iff,Strings.allowed_iff,and_assoc]

end JsProof.Test262.RegExpCharacterClasses.EscapeFlow
