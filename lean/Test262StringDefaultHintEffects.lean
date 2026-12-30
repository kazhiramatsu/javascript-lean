import Test262StringDefaultHintExpression

/-! Successful expression evaluation yields the actual conversion
relation, method order and final property operations in that heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

namespace JsProof.Test262.StringDefaultHint
open Objects
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open Values (Datum Text Number)

inductive Evaluated (h : World) : Query → Objects.Value → World → Prop
  | loose : box h x = some i → Coerced h none i a t →
      Evaluated h (.loose x s) (.primitive (.flag (decide (a = s)))) t
  | add : box h x = some i → Right.resolve h y = some b →
      Compound.Calculated arithmetic .add h (.object i) b (.normal v,t) →
      Evaluated h (.add x y) v t
  | field : recordId h obj = some i → box h x = some j →
      Coerced h (some .string) j s t → owned t i s = some d →
      Get getter t i (.string s) (.object i) 3 (.normal v,u) →
      Evaluated h (.field obj x) v u
  | member : box h x = some j → StringScripts.evaluate (literal fs) h = some (o,t) →
      objectId o = some i → Coerced t (some .string) j s u → owned u i s = some d →
      Search u i (.string s) 3 (some found) →
      Evaluated h (.member x fs) (.primitive (.flag true)) u

theorem normal_result {step : Option (Outcome State Objects.Value)}
    (ok : step.bind normal = some (v,t)) : step = some (.normal v,t) := by
  obtain ⟨⟨c,u⟩,yes,done⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | normal => cases done; exact yes
  | _ => cases done

theorem evaluated (ok : evaluate h q = some (v,t)) : Evaluated h q v t := by
  cases q with
  | loose x s =>
    obtain ⟨i,ref,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨a,u⟩,yes,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact .loose ref (coerced yes)
  | add x y =>
    obtain ⟨i,ref,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨b,right,done⟩ := Assign.bind_some_iff.mp rest
    exact .add ref right (Compound.calculate_iff.mp (normal_result done))
  | field obj x =>
    obtain ⟨i,ref,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨j,arg,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨s,u⟩,cast,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,own,done⟩ := Assign.bind_some_iff.mp rest
    exact .field ref arg (coerced cast) own (StringScripts.lookup_iff.mp (normal_result done))
  | member x fs =>
    obtain ⟨j,arg,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨o,y⟩,recorded,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨i,ref,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨s,u⟩,cast,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,own,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨hit,yes,done⟩ := Assign.bind_some_iff.mp rest
    cases hit with
    | none => cases done
    | some =>
      cases done
      exact .member arg recorded ref (coerced cast) own (search_iff.mpr yes)

end JsProof.Test262.StringDefaultHint
