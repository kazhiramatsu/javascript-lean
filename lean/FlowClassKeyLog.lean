import FlowClassKeyProbe
import FlowClassEnumeration

/-! Compare the observable sequence of initializer effects. Keep the
    freshly allocated expected array in the output heap and check length
    and each dense index of the saved log in order. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassFieldKeys.KeyFlow
open Objects
open GeneratorMeta (V key str num flag)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open ObjectBox (World State put)
open SuperMethod.MethodFlow (Code)
open ClassProcess (Site)
open Flow.Linear.Commands (receipt)
open Values (Text)
open ClassStatic (factory literals)

def indices (o : Object) (offset : Nat) : List V → Code Unit
  | [] => .done ()
  | x::xs =>
    .read fun _ => insist (decide (o.own (Assign.indexKey offset) = some (.fresh x)))
      (indices o (offset+1) xs)

theorem indices_effect (o offset vs h) :
    effect (indices o offset vs) h =
      if matchesAt o offset vs then some (receipt h) else none := by
  induction vs generalizing offset with
  | nil => rfl
  | cons x xs ih =>
    rw [indices,effect,matchesAt]
    cases decide (o.own (Assign.indexKey offset) = some (.fresh x)) with
    | false => rfl
    | true => exact ih _

def compareLog (xs : List Text) : Code Unit :=
  (localValue "x").bind fun
    | .object i =>
      .read fun h =>
      insist (h.extra.arrays.contains i) <|
      fetch (h.node i) fun a =>
        let vs := literals xs
        (Flow.Enumeration.create factory vs).bind fun _ =>
          insist (decide (vs.length ≤ Arrays.maxLength)) <|
          insist (decide (Arrays.lengthOf a = some (vs.length,true))) <|
          indices a 0 vs
    | _ => .blocked "invalid log binding"

theorem compare_effect (xs h) :
    effect (compareLog xs) h = (ClassFieldKeys.compare h xs).map receipt := by
  rw [compareLog,sequence,local_effect,ClassFieldKeys.compare]
  cases ObjectBox.lookup h "x" with
  | none => rfl
  | some v =>
    cases v with
    | object i =>
      dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,effect]
      cases h.extra.arrays.contains i with
      | false => rfl
      | true =>
        rw [test]
        change (guard true : Option Unit) >>= _ = _
        dsimp only [guard,Option.pure_def]
        rw [ite_eq_left (Eq.refl true)]
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        cases h.node i with
        | none => rfl
        | some o =>
          dsimp only [Option.bind_eq_bind,Option.bind_some,fetch]
          rw [sequence,Flow.Enumeration.create_effect]
          cases Objects.Enumerate.create factory h (literals xs) with
          | none => rfl
          | some pair =>
            dsimp only [Option.bind_eq_bind,Option.bind_some]
            cases decide ((literals xs).length ≤ Arrays.maxLength) with
            | false => rfl
            | true =>
              cases decide (Arrays.lengthOf o = some ((literals xs).length,true)) with
              | false => rfl
              | true =>
                rw [show insist true = fun (p : Code Unit) => p by rfl]
                rw [indices_effect]
                cases matchesAt o 0 (literals xs) <;> rfl
    | _ => rfl

end JsProof.Test262.ClassFieldKeys.KeyFlow
