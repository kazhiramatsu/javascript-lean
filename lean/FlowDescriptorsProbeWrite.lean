import FlowDescriptorsEffect

/-!
The writable probe can read a different property after the trial.
Retain the initial value across the write and only undo a successful
readback, using the state after that read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 5000
namespace JsProof.Test262.Descriptors
open Values Objects DescriptorScripts
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next lift normal require inspect prepare)

variable {sys : Runtime} {h t u : Store} {strict helper : Bool}
  {x : V} {result : Objects.Completion V} {e : DescriptorScripts.Expr} {a : DescriptorScripts.Action}
variable {i : ObjectId} {k read : Key} {had flag : Bool} {value : Option V}

def writeTrial (i : ObjectId) (k read : Key) (had : Bool) (value : Option V) : Code Bool :=
  (Flow.Plan.action (fun h => readKey h i k) "old value unavailable").bind fun old =>
    .read fun a => match trialValue a i k old value with
      | none => .blocked "no trial value"
      | some proposed =>
        (prepare fun s => tryWrite s i k proposed).bind fun _ =>
        (Flow.Plan.action (fun b => readKey b i read) "readback unavailable").bind fun seen =>
          if Test262.Properties.same seen proposed then
            (prepare fun c => undoWrite c i k had old).bind fun _ => .done true
          else .done false

theorem writeTrial_iff : Runs sys (writeTrial i k read had value) h flag t ↔
    writeCheck h i k read had value = some (flag,t) := by
  rw [writeTrial,writeCheck,Runs.bind_iff]
  constructor
  · rintro ⟨old,a,initial,tail⟩
    rw [Runs.read_iff] at tail
    cases test : trialValue a i k old value with
    | none => rw [test] at tail; cases tail
    | some proposed =>
      rw [test,Runs.bind_iff] at tail
      obtain ⟨_,b,wrote,more⟩ := tail
      obtain ⟨seen,c,readBack,last⟩ := Runs.bind_iff.mp more
      refine Assign.bind_some_iff.mpr ⟨(old,a),Runs.action_iff.mp initial,
        Assign.bind_some_iff.mpr ⟨proposed,test,
        Assign.bind_some_iff.mpr ⟨b,Flow.ObjectEffect.prepare_iff.mp wrote,
        Assign.bind_some_iff.mpr ⟨(seen,c),Runs.action_iff.mp readBack,?_⟩⟩⟩⟩
      dsimp only
      cases equal : Test262.Properties.same seen proposed with
      | false =>
        rw [equal] at last
        cases last
        rfl
      | true =>
        rw [equal] at last
        obtain ⟨_,_,undo,done⟩ := Runs.bind_iff.mp last
        cases done
        exact Assign.bind_some_iff.mpr ⟨_,Flow.ObjectEffect.prepare_iff.mp undo,rfl⟩
  · intro hit
    obtain ⟨⟨old,a⟩,initial,tail⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨proposed,test,tail⟩ := Assign.bind_some_iff.mp tail
    obtain ⟨b,wrote,more⟩ := Assign.bind_some_iff.mp tail
    obtain ⟨⟨seen,c⟩,readBack,last⟩ := Assign.bind_some_iff.mp more
    refine ⟨old,a,Runs.action_iff.mpr initial,Runs.read_iff.mpr ?_⟩
    rw [test]
    refine Runs.bind_iff.mpr ⟨(),b,Flow.ObjectEffect.prepare_iff.mpr wrote,
      Runs.bind_iff.mpr ⟨seen,c,Runs.action_iff.mpr readBack,?_⟩⟩
    dsimp only at last
    cases equal : Test262.Properties.same seen proposed with
    | false =>
      rw [equal] at last
      cases last
      exact .done
    | true =>
      rw [equal] at last
      obtain ⟨_,undo,done⟩ := Assign.bind_some_iff.mp last
      cases done
      exact Runs.bind_iff.mpr ⟨(),_,Flow.ObjectEffect.prepare_iff.mpr undo,.done⟩

end JsProof.Test262.Descriptors
