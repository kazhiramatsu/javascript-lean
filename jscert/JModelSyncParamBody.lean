import JModelSyncParamLookup

/-!
Check the live cell first. A failed first assertion skips the closure.
Only a passing closure assertion reaches the counter increment. These
stops have explicit receipts, separate from an unsupported lookup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.ParamEval
open Test262 Test262.SyncEvalParams
open Test262.AsyncEvalParams.Inner (Declaration)
open Flow (Runs)
open Flow.Linear (Code machine require require_iff fetch)
variable {s t u : SyncEvalParams.Store} {target : Target} {d : Declaration} {g : Global}
  {a : SyncEvalParams.Arrow} {b : SyncEvalParams.Block} {p : SyncEvalParams.Program}
  {e : Entry} {r : Receipt}

variable {v : Cell}

def compareSaved (v : Cell) (expected : Values.Text) (total : Nat) (answer : Cell) : Receipt :=
  if answer ≠ .text expected then ⟨v,some answer,0,.closure⟩
  else afterCount v (some answer) total

def assertions (b : SyncEvalParams.Block) (raw : Cell) : Code SyncEvalParams.Store Receipt :=
  let v := raw.view b.typeOf
  if v ≠ .text b.expected then .done ⟨v,none,0,.first⟩
  else match b.saved with
    | none => .done (afterCount v none b.total)
    | some expected =>
      callSaved.bind fun answer => .done (compareSaved v expected b.total answer)

theorem assertions_iff :
    Runs machine (assertions b v) s r t ↔ b.attempt v s.invoke = some r ∧ s = t := by
  unfold assertions SyncEvalParams.Block.attempt
  dsimp only
  by_cases fail : v.view b.typeOf ≠ .text b.expected
  · rw [ite_eq_left fail,ite_eq_left fail,Runs.done_iff]
    exact and_congr_left fun _ => ⟨congrArg some,Option.some.inj⟩
  · rw [ite_eq_right fail,ite_eq_right fail]
    cases b.saved with
    | none =>
      rw [Runs.done_iff]
      exact and_congr_left fun _ => ⟨congrArg some,Option.some.inj⟩
    | some value =>
      rw [Runs.bind_iff]
      constructor
      · rintro ⟨answer,_,called,done⟩
        obtain ⟨yes,rfl⟩ := saved_iff.mp called
        obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp done
        rw [yes]
        unfold compareSaved
        by_cases test : answer ≠ .text value
        · simp only [Option.bind_eq_bind,Option.bind_some,ite_eq_left test]; exact ⟨rfl,trivial⟩
        · simp only [Option.bind_eq_bind,Option.bind_some,ite_eq_right test]; exact ⟨rfl,trivial⟩
      · rintro ⟨ok,rfl⟩
        obtain ⟨answer,called,last⟩ := Objects.Assign.bind_some_iff.mp ok
        refine ⟨answer,s,saved_iff.mpr ⟨called,rfl⟩,Runs.done_iff.mpr ⟨?_,rfl⟩⟩
        unfold compareSaved
        by_cases test : answer ≠ .text value
        · rw [ite_eq_left test] at last ⊢; exact Option.some.inj last
        · rw [ite_eq_right test] at last ⊢; exact Option.some.inj last

def body (b : SyncEvalParams.Block) : Code SyncEvalParams.Store Receipt :=
  .read fun before => .write (before.enter b.binding)
    ((resolve bodyChain).bind (assertions b))

theorem body_iff : Runs machine (body b) s r t ↔ b.run s = some r ∧ s.enter b.binding = t := by
  rw [body,Runs.read_iff,Runs.write_iff,Runs.bind_iff,SyncEvalParams.Block.run]
  constructor
  · rintro ⟨raw,_,lookup,test⟩
    obtain ⟨yes,rfl⟩ := resolve_iff.mp lookup
    obtain ⟨ok,state⟩ := assertions_iff.mp test
    exact ⟨Objects.Assign.bind_some_iff.mpr ⟨raw,yes,ok⟩,state⟩
  · rintro ⟨ok,rfl⟩
    obtain ⟨raw,yes,last⟩ := Objects.Assign.bind_some_iff.mp ok
    exact ⟨raw,_,resolve_iff.mpr ⟨yes,rfl⟩,assertions_iff.mpr ⟨last,rfl⟩⟩

theorem skipped (wrong : v.view b.typeOf ≠ .text b.expected) :
    Runs machine (assertions b v) s ⟨v.view b.typeOf,none,0,.first⟩ s := by
  unfold assertions
  dsimp only
  rw [ite_eq_left wrong]
  exact .done

end JsProof.JSCert.Registered.ParamEval
