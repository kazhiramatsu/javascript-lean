import FlowBinaryExpr

/-!
A missing result cannot satisfy an exception assertion. For a thrown
object, read the expected constructor in the entry world and the actual
constructor in the world left by the throw. Compare identities there.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryComposition
open Values Objects BinaryScript
open GeneratorMeta (V key str flag num)
open Objects.Compound (Binary)
open Flow.Effect (Implements)

variable {sys : Runtime} {h t u : World} {strict : Bool} {r : Reply}
  {v x y : V} {fault : Fault} {e left right : BinaryScript.Expr}
variable {q : Term} {kind : Fault} {name : String} {i : ObjectId}

def expectFault (q : Term) (kind : Fault) (allowNormal : Bool) : Code Unit :=
  q.bind fun
    | .ok _ => if allowNormal then .done () else .blocked "expected an exception"
    | .error e => if kind = e then .done () else .blocked "wrong exception"

theorem error_iff {allowNormal : Bool} :
    Flow.Runs sys (expectFault q kind allowNormal) h () t ↔
      (allowNormal = true ∧ ∃ v, Flow.Runs sys q h (.ok v) t) ∨
      Flow.Runs sys q h (.error kind) t := by
  rw [expectFault,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨reply,u,body,check⟩
    cases reply with
    | ok v =>
      dsimp only at check
      split at check
      · next yes => cases check; exact .inl ⟨yes,v,body⟩
      · cases check
    | error e =>
      dsimp only at check
      split at check
      · next same => cases check; cases same; exact .inr body
      · cases check
  · rintro (⟨yes,_,body⟩|err)
    · exact ⟨_,_,body,by rw [yes]; exact .done⟩
    · exact ⟨_,_,err,by dsimp only; rw [ite_eq_left rfl]; exact .done⟩

theorem raises_iff :
    Flow.Runs sys (expectFault (expr strict e) kind false) h () t ↔
    evaluate strict e h = some (.error kind,t) := by
  rw [error_iff]
  constructor
  · rintro (⟨bad,_⟩|err)
    · cases bad
    · exact expr_iff.mp err
  · exact fun err => .inr (expr_iff.mpr err)

theorem tolerated_iff :
    Flow.Runs sys (expectFault (expr strict e) kind true) h () t ↔
    (∃ v, evaluate strict e h = some (.ok v,t)) ∨ evaluate strict e h = some (.error kind,t) := by
  rw [error_iff,and_iff_right rfl]
  exact or_congr (exists_congr fun _ => expr_iff) expr_iff

theorem missing_fault {allowNormal : Bool} (absent : evaluate strict e h = none) :
    ¬ Flow.Runs sys (expectFault (expr strict e) fault allowNormal) h () t := by
  intro ran
  obtain ⟨_,_,body,_⟩ := Flow.Runs.bind_iff.mp ran
  exact unknown absent body

def verifyConstructor (expected : V) (i : ObjectId) : Code Unit :=
  .read fun t =>
    if readData t i (key "constructor") = some expected then .done ()
    else .blocked "wrong or inaccessible constructor"

theorem verify_iff : Flow.Runs sys (verifyConstructor v i) h () t ↔
    readData h i (key "constructor") = some v ∧ h = t := by
  rw [verifyConstructor,Flow.Runs.read_iff]
  split
  · next same => rw [Flow.Runs.done_iff,and_iff_right rfl,and_iff_right same]
  · next ne => exact ⟨fun bad => (by cases bad),fun h => False.elim (ne h.1)⟩

def checkUser (name : String) (q : Term) : Code Unit :=
  .read fun h => match BinaryScript.lookup h name with
    | none => .blocked "missing user constructor"
    | some expected =>
      q.bind fun
        | .error (.thrown (.object i)) => verifyConstructor expected i
        | _ => .blocked "expected a thrown object"

theorem user_iff : Flow.Runs sys (checkUser name q) h () t ↔
    ∃ ctor i, BinaryScript.lookup h name = some ctor ∧
      Flow.Runs sys q h (.error (.thrown (.object i))) t ∧
      readData t i (key "constructor") = some ctor := by
  rw [checkUser,Flow.Runs.read_iff]
  cases bound : BinaryScript.lookup h name with
  | none => exact ⟨fun bad => (by cases bad),fun ⟨_,_,bad,_⟩ => by cases bad⟩
  | some ctor =>
    rw [Flow.Runs.bind_iff]
    constructor
    · rintro ⟨r,u,first,rest⟩
      cases r with
      | ok => cases rest
      | error err =>
        cases err with
        | thrown x =>
          cases x with
          | object i =>
            obtain ⟨ok,rfl⟩ := verify_iff.mp rest
            exact ⟨ctor,i,rfl,first,ok⟩
          | _ => cases rest
        | _ => cases rest
    · rintro ⟨_,_,same,first,get⟩
      cases same
      exact ⟨_,_,first,verify_iff.mpr ⟨get,rfl⟩⟩

theorem user_matches : Flow.Runs sys (checkUser name (expr strict e)) h () t ↔
    ExpectedUser h name (evaluate strict e h) t :=
  user_iff.trans <| exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr expr_iff Iff.rfl

theorem constructor_read (ran : Flow.Runs sys (checkUser name (expr strict e)) h () t)
    (call : Objects.Calls State) :
    ∃ ctor i, BinaryScript.lookup h name = some ctor ∧
      Flow.Runs sys (expr strict e) h (.error (.thrown (.object i))) t ∧
      Objects.Get call t i (key "constructor") (.object i) t.nodes.length (.normal ctor,t) := by
  obtain ⟨ctor,i,bound,thrown,found⟩ := user_iff.mp ran
  exact ⟨ctor,i,bound,thrown,data_get found call⟩

end JsProof.Test262.BinaryComposition
