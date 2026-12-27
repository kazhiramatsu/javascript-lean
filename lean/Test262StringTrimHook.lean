import Test262StringTrimApply

/-! Sufficient conditions for calling the first ordinary string
conversion method. Successful dispatch proves a complete trim trace
without repeating any getter or method call. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringTrim
open Objects
open Objects.Strings
open Values (Text)
open StringScripts (World State)

def dispatch (ops : Ops State) (h : World) (i fn : ObjectId) : Option (Text × World) := do
  let (.normal exotic,u) ← ops.conversion.get h i (.symbol ops.toPrimitive) | none
  guard (exotic = .undef)
  let (.normal method,v) ← ops.conversion.get u i Conversion.toStringKey | none
  guard (method = .object fn)
  guard (ops.conversion.callable v method)
  let (.normal (.primitive (.text s)),t) ← ops.conversion.call v method (.object i) [] | none
  guard (allowed s)
  return (s,t)

def Dispatched (ops : Ops State) (h : World) (i fn : ObjectId) (s : Text) (t : World) :=
  ∃ u v,
    ops.conversion.get h i (.symbol ops.toPrimitive) = some (.normal .undef,u) ∧
    ops.conversion.get u i Conversion.toStringKey = some (.normal (.object fn),v) ∧
    ops.conversion.callable v (.object fn) = true ∧
    ops.conversion.call v (.object fn) (.object i) [] = some (.normal (.primitive (.text s)),t) ∧
    Text.Representable s

theorem dispatched (ok : dispatch ops h i fn = some (s,t)) : Dispatched ops h i fn s t := by
  obtain ⟨⟨c,u⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | typeError | throwValue => cases rest
  | normal exotic =>
    obtain ⟨_,absent,afterMask⟩ := Assign.bind_some_iff.mp rest
    by_cases empty : exotic = .undef
    · cases empty
      obtain ⟨⟨result,v⟩,second,secondTail⟩ := Assign.bind_some_iff.mp afterMask
      cases result with
      | typeError | throwValue => cases secondTail
      | normal method =>
        obtain ⟨_,matched,afterGet⟩ := Assign.bind_some_iff.mp secondTail
        by_cases hit : method = .object fn
        · cases hit
          obtain ⟨_,valid,afterValid⟩ := Assign.bind_some_iff.mp afterGet
          obtain ⟨out,call,last⟩ := Assign.bind_some_iff.mp afterValid
          split at last
          next str w =>
            cases yes : allowed str <;> rw [yes] at last <;> cases last
            cases callable : ops.conversion.callable v (.object fn) <;>
              rw [callable] at valid <;> cases valid
            exact ⟨u,v,first,second,callable,call,allowed_iff.mp yes⟩
          next => cases last
        · simp only [guard,hit,ite_false] at matched
          cases matched
    · simp only [guard,empty,ite_false] at absent
      cases absent

theorem Dispatched.converted (step : Dispatched ops h i fn s t) :
    toText ops h (.object i) = some (.normal s,t) := by
  obtain ⟨u,v,absent,lookup,valid,call,ok⟩ := step
  apply coerce_iff.mpr
  refine .value (x := .primitive (.text s)) ?_ ?_
  · apply Conversion.Exotic.FromObject.fallback absent rfl
    apply Conversion.Ordinary.immediate
    exact Conversion.Attempts.called lookup valid call
  · rw [Codec.asText,Codec.render]
    exact ite_eq_left (allowed_iff.mpr ok)

theorem Dispatched.trimmed (step : Dispatched ops h i fn s t)
    (same : Harness.same (.text (Trimming.strip .both s)) (.text expected) = true) :
    Trimmed ops h (.object i) expected t := by
  have proof := step.converted
  have valid := representable proof
  exact ⟨rfl,s,_,proof,valid,run_iff.mp (Form.normal_iff.mpr
    ⟨rfl,s,proof,valid,Form.answer_iff.mp rfl,rfl⟩),Trimming.strip_iff.mp rfl,same⟩

end JsProof.Test262.StringTrim
