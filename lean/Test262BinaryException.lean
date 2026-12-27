import Test262BinaryEval

/-!
A user constructor is read before invoking the callback. The thrown
value must be an object and its constructor is read afterwards, in
the state left by the throw. Matching by name alone is insufficient.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryScript
open Values Objects
open GeneratorMeta (V key str flag num unpack repack guarded)
open Objects.Compound (Binary)

def thrownObject : Step → Option (ObjectId × World)
  | some (.error (.thrown (.object i)),t) => some (i,t)
  | _ => none

theorem thrown_iff : thrownObject out = some (i,t) ↔
    out = some (.error (.thrown (.object i)),t) := by
  constructor
  · intro ok
    cases out with
    | none => cases ok
    | some q =>
      obtain ⟨r,u⟩ := q
      cases r with
      | ok => cases ok
      | error e =>
        cases e with
        | thrown v => cases v <;> cases ok; rfl
        | _ => cases ok
  · rintro rfl; rfl

def expectUser (h : World) (name : String) (out : Step) : Option World := do
  let expected ← lookup h name
  let (i,t) ← thrownObject out
  let actual ← readData t i (key "constructor")
  guard (decide (actual = expected))
  return t

def ExpectedUser (h : World) (name : String) (out : Step) (t : World) : Prop :=
  ∃ ctor i, lookup h name = some ctor ∧
    out = some (.error (.thrown (.object i)),t) ∧
    readData t i (key "constructor") = some ctor

theorem expectUser_iff : expectUser h name out = some t ↔ ExpectedUser h name out t := by
  constructor
  · intro ok
    unfold expectUser at ok
    obtain ⟨ctor,bound,rest⟩ := unpack ok
    obtain ⟨⟨i,u⟩,thrown,rest⟩ := unpack rest
    obtain ⟨actual,get,rest⟩ := unpack rest
    obtain ⟨_,equal,done⟩ := unpack rest
    cases done
    have eq := of_decide_eq_true (guarded equal)
    subst actual
    exact ⟨ctor,i,bound,thrown_iff.mp thrown,get⟩
  · rintro ⟨ctor,i,bound,thrown,get⟩
    rw [expectUser,bound,thrown]
    dsimp only [Bind.bind,Option.bind,thrownObject]
    rw [get]
    dsimp only [Option.bind]
    rw [decide_eq_true rfl]
    rfl

theorem ExpectedUser.constructor_read (ok : ExpectedUser h name out t) (call : Objects.Calls State) :
    ∃ ctor i, lookup h name = some ctor ∧ out = some (.error (.thrown (.object i)),t) ∧
      Objects.Get call t i (key "constructor") (.object i) t.nodes.length (.normal ctor,t) := by
  obtain ⟨ctor,i,bound,thrown,read⟩ := ok
  exact ⟨ctor,i,bound,thrown,data_get read call⟩

end JsProof.Test262.BinaryScript
