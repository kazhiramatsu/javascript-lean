import Test262TemporalShiftSeriesRun

/-!
Join every declaration and helper check to the original byte sequence.
The receiver family is derived from the first observation.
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

theorem chosen {ts : Tokens} (hit : parse ts = some p) :
    Read.family p.steps = some p.family := by
  obtain ⟨_,_,hit⟩ := Assign.bind_some_iff.mp hit
  obtain ⟨_,found,hit⟩ := Assign.bind_some_iff.mp hit
  cases hit
  exact found

def Certified (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ z, Run strict (host p.family) p.family (world p.family) [] (fun _ => 0) p.steps z ∧
      (world p.family).extendsHeap z

theorem prove {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) :=
  let result := verified strict (chosen parsed) ok
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,result,realized result⟩

end JsProof.Test262.TemporalShiftSeries
