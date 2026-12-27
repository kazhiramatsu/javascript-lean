import Test262StringNullHookRealm

/-! The null value short-circuits GetMethod. The subsequent ordinary
ToPrimitive uses the string hint and terminates after toString. Its
second candidate valueOf would throw if called. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.StringNullHook
open Objects
open Values (Text)
open Strings.Protocol (Method Hook Input Edition)
open StringScripts (getter World)

def request (m : Method) (s : Text) (arg : Objects.Value) : Input :=
  ⟨m,text s,pattern,arg⟩

theorem absent (m : Method) (s q : Text) (extra : Option Text) (arg : Objects.Value)
    (ed : Edition) :
    Strings.Protocol.Executed ed (ops q extra) (request m s arg) (heap m.hook extra)
      (.normal none,heap m.hook extra) := by
  apply Strings.Protocol.run_iff.mp
  cases m <;> cases ed <;> cases extra <;> rfl

theorem lookup (m : Method) (s q : Text) (extra : Option Text) (arg : Objects.Value) :
    Strings.Protocol.getV (ops q extra) (heap m.hook extra) (request m s arg) =
      some (.normal (.primitive .null),heap m.hook extra) := by
  have direct : Get getter (heap m.hook extra) target (key m.hook) pattern 3
      (.normal (.primitive .null),heap m.hook extra) :=
    ⟨_,.own (own ..).1 (own m.hook extra).2.1,.data⟩
  exact get_iff.mp direct

theorem stringFirst (m : Hook) (q : Text) (extra : Option Text) :
    let lib := (ops q extra).strings
    let h := heap m extra
    Conversion.Attempts lib.conversion h target Conversion.toStringKey
      (.normal (some (text q)),h) ∧
      lib.conversion.get h target Conversion.valueOfKey = some (.normal (.object fail),h) ∧
      lib.conversion.call h (.object fail) pattern [] = some (StringScripts.raiseError h) := by
  dsimp only
  have conv := (own m extra).2.2
  have node := (own m extra).1
  refine ⟨.called (t := heap m extra) (v := .object convert) (out := (.normal (text q),heap m extra))
    ?_ ?_ ?_,?_,?_⟩
  · exact get_iff.mp ⟨_,.own node conv.1,.data⟩
  · cases extra <;> rfl
  · cases extra <;> rfl
  · exact get_iff.mp ⟨_,.own node conv.2,.data⟩
  · cases extra <;> rfl

theorem converted (m : Hook) (extra : Option Text) (good : Strings.allowed q = true) :
    let lib := (ops q extra).strings
    let h := heap m extra
    Strings.Coerced lib h pattern .string lib.codec.asText (.normal q,h) := by
  refine .value (x := text q) (t := heap m extra) ?_ ?_
  · apply Conversion.Exotic.FromObject.fallback (method := .undef) (t := heap m extra)
    · cases m <;> cases extra <;> rfl
    · rfl
    · exact .immediate (stringFirst m q extra).1
  · change (if Strings.allowed q then some (Objects.Completion.normal q) else none) = _
    rw [ite_eq_left good]

end JsProof.Test262.StringNullHook
