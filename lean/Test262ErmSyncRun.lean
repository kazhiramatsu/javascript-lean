import Test262ErmSyncMove

/-!
Each successive client begins on its predecessor's resulting heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmSync
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family load gate Reads load_iff)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame Env resolve hooks)
open ErmOrder (Method)
open ErmLocal (runLocal local_trace stack useName)

def dispose : List ResourceEffect.Op := [.close "newStack" false,.close "stack" false]

def run : Program → Option World
  | .nullish a b => do
    let h ← skip (.primitive .null) a realm
    skip .undef b h
  | .move a ans b => do
    let h ← pending realm
    let f ← transfer true a h
    let z ← ResourceEffect.run dispose f
    let t ← compare z.env z.heap ans
    let u ← transfer false b t
    pure u.heap

inductive Execution : Program → World → Prop where
  | nullish : Skipped (.primitive .null) a realm h → Skipped .undef b h t →
      Execution (.nullish a b) t
  | move : pending realm = some h → Transferred true a h f →
      ResourceEffect.Trace dispose f z → compare z.env z.heap ans = some t →
      Transferred false b t u → Execution (.move a ans b) u.heap

theorem executed {p h} (ok : run p = some h) : Execution p h := by
  cases p with
  | nullish a b =>
    rw [run] at ok
    obtain ⟨u,first,second⟩ := (Assign.bind_some_iff (x := skip (.primitive .null) a realm)).mp ok
    exact .nullish (skipped (.inl rfl) first) (skipped (.inr rfl) second)
  | move a ans b =>
    rw [run] at ok
    obtain ⟨t,attempt,rest⟩ := (Assign.bind_some_iff (x := pending realm)).mp ok
    obtain ⟨f,first,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨z,close,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨r,check,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨u,second,last⟩ := Assign.bind_some_iff.mp rest
    cases last
    exact .move attempt (transferred first) (ResourceEffect.executed close) check (transferred second)

def Runs (p : Program) := ∃ h, run p = some h ∧ Execution p h
def approved (p : Program) := (run p).isSome

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · intro ok
    cases answer : run p with
    | none => rw [approved,answer] at ok; cases ok
    | some s => exact ⟨s,answer,executed answer⟩
  · rintro ⟨s,h,_⟩; rw [approved,h]; rfl

end JsProof.Test262.ErmSync
