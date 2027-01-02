import JModelLiteralNames

/-!
The properties named eval and arguments refer to two installed user
methods. The first assertion gates lookup of the second method. Both
calls use the original home object and share the updated store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.LiteralPlan
open Test262 LiteralMethod Flow.Linear
open GeneratorMeta (num ascii)

def special (strict : Bool) (a b x y : Nat) : Task Report :=
  fresh.bind fun home =>
  (install home .ordinary "eval" strict 0 (.constant (num a))).bind fun _ =>
  (install home .ordinary "arguments" strict 0 (.constant (num b))).bind fun _ =>
  (saveAs "o" (.object home)).bind fun _ =>
  .read fun h => fetch (refer h home (ascii "eval") .ordinary) fun f =>
  (call f (.explicit home) [] false).bind fun first =>
    let probe := Probe.same first (num x)
    insist probe.test <| .read fun t =>
      fetch (refer t home (ascii "arguments") .ordinary) fun g =>
      (call g (.explicit home) [] false).bind fun second =>
      record [probe,.same second (num y)]

theorem special_eq (strict : Bool) (a b x y : Nat) :
    effect (special strict a b x y) initial =
      (LiteralMethod.special strict a b x y).map packed := by
  rw [special,sequence,fresh,emit_effect,Option.bind_eq_bind,Option.bind_some,sequence,
    install_eq,LiteralMethod.special]
  generalize initial.allocate LiteralMethod.fresh = pair
  obtain ⟨home,h⟩ := pair
  dsimp only
  cases once h home .ordinary "eval" strict 0 (.constant (num a)) with
  | none => rfl
  | some pair =>
    obtain ⟨_,t⟩ := pair
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [sequence,install_eq]
    cases once t home .ordinary "arguments" strict 0 (.constant (num b)) with
    | none => rfl
    | some pair =>
      obtain ⟨_,u⟩ := pair
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [sequence,saveAs,emit_effect,Option.bind_eq_bind,Option.bind_some,effect,
        Flow.Linear.lookup]
      let s := save u "o" (.object home)
      cases refer s home (ascii "eval") .ordinary with
      | none => rfl
      | some f =>
        dsimp only [Option.bind_eq_bind,Option.bind]
        rw [sequence,call_eq]
        cases LiteralMethod.call s f (.explicit home) [] false with
        | none => rfl
        | some pair =>
          obtain ⟨first,r⟩ := pair
          dsimp only [Option.bind_eq_bind,Option.bind]
          rw [Flow.Linear.test]
          cases (Probe.same first (num x)).test with
          | false => rfl
          | true =>
            dsimp only [guard,ite_true,pure,Option.bind_eq_bind,Option.bind]
            rw [effect,Flow.Linear.lookup]
            cases refer r home (ascii "arguments") .ordinary with
            | none => rfl
            | some g =>
              dsimp only [Option.bind_eq_bind,Option.bind]
              rw [sequence,call_eq]
              cases LiteralMethod.call r g (.explicit home) [] false with
              | none => rfl
              | some pair => cases pair; rfl

end JsProof.JSCert.Registered.LiteralPlan
