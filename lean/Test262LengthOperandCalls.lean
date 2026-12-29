import Test262KeyOperand
import ObjectArraySetLengthLaws

/-! A successful object operand must run a method on the original
receiver. An absent or non-callable method is not a primitive, and
cannot explain success. The restricted heap contains no user getters.
Slots for @@toPrimitive are absent. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.LengthOperand
open Objects
open KeyOperand (World State V ops)
open Values (Number)

def numbers : Objects.Strings.Ops State where
  codec := ⟨NumberText.render,fun _ => none,NumericText.toNumber⟩
  conversion := ops
  toPrimitive := 0
  isRegExp := fun _ _ => none

variable {h t : World} {i : ObjectId} {k : Key}

theorem unchanged {v} (ok : ops.get h i k = some (.normal v,t)) : t = h := by
  change (Objects.search h i k h.nodes.length).map _ = _ at ok
  cases hit : Objects.search h i k h.nodes.length with
  | none => rw [hit] at ok;cases ok
  | some a =>
    rw [hit] at ok
    change some (readDescriptor KeyOperand.noAccessors h (.object i)
      (a.map Found.descriptor)) = _ at ok
    cases r : a.map Found.descriptor with
    | none => rw [r] at ok;cases ok;rfl
    | some d =>
      rw [r] at ok
      cases d with
      | data => cases ok;rfl
      | accessor g _ _ _ => cases g <;> cases ok;rfl

theorem attempts {r} (steps : Conversion.Attempts ops h i k (.normal r,t)) :
    (r = none ∧ t = h) ∨ ∃ f, t.extra.calls = h.extra.calls ++ [(f,i)] := by
  have ok := steps.run
  unfold Conversion.attempt at ok
  obtain ⟨⟨a,s⟩,look,ok⟩ := Assign.bind_some_iff.mp ok
  cases a with
  | typeError | throwValue => cases ok
  | normal v =>
    cases unchanged look
    dsimp only [Outcome.bind] at ok
    split at ok
    · cases call : ops.call h v (.object i) [] with
      | none => rw [call] at ok;cases ok
      | some result =>
        rw [call] at ok
        obtain ⟨c,u⟩ := result
        cases v with
        | object f =>
          have add := KeyOperand.invocation (fn := f) (receiver := i)
            (h := h) (answer := c) (t := u) call
          have same : u = t := congrArg Prod.snd (Option.some.inj ok)
          cases same
          exact .inr ⟨f,add⟩
        | _ => cases call
    · cases ok;exact .inl ⟨rfl,rfl⟩

theorem recorded {p} (step : Conversion.Ordinary ops h i .number (.normal p,t)) :
    h.extra.calls.length < t.extra.calls.length := by
  generalize final : (Objects.Completion.normal p,t) = out at step
  cases step with
  | typeError | thrown => cases final
  | immediate got =>
    cases final
    obtain ⟨bad,_⟩ | ⟨f,trace⟩ := attempts got
    · cases bad
    · rw [trace,List.length_append];exact Nat.lt_succ_self _
  | @fallback s second skipped ran =>
    obtain ⟨r,w⟩ := second
    cases r with
    | typeError | throwValue => cases final
    | normal v =>
      cases v with
      | none => cases final
      | some x =>
        cases final
        obtain ⟨bad,_⟩ | ⟨f,trace⟩ := attempts ran
        · cases bad
        rw [trace,List.length_append]
        obtain ⟨_,eq⟩ | ⟨g,pre⟩ := attempts skipped
        · rw [eq];exact Nat.lt_succ_self _
        · rw [pre,List.length_append];exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)

end JsProof.Test262.LengthOperand
