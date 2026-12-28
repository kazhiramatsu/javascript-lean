import Test262EvalArgumentsObserve

/-!
Recover the actual parsed inner program and post-state from each successful run. The empty spread witness includes a single terminal step and zero reads of value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalArguments
open Values (Text Datum Number)
open Objects (ObjectId Heap)
open Objects.CallSequence (Argument Action single collect Collected)
open GeneratorMeta (V unpack repack ascii num)
open EvalResult (Engine Completion Site perform Performs perform_iff)

theorem scopeVerified {strict a outer inner want after count t}
    (r : Runs strict (.scope a outer inner want after count) t) :
    ∃ n, decoded a.first n ∧ t = completedWorld strict a outer inner n ∧
      num n = num want ∧ outer = after ∧ count = a.stream.length + 1 ∧
      t.extra.reads = a.stream.length := by
  obtain ⟨answer,h,run,ok⟩ := r
  obtain ⟨n,src⟩ := firstSource (argumentOrder _ a) run
  have eq := Option.some.inj ((beginEval_iff.mpr run).symm.trans
    (localWrite src strict outer inner want count after))
  cases eq
  obtain ⟨eq,hits,unchanged,calls⟩ := confirmed ok
  cases eq
  obtain ⟨prior,current,len,reads⟩ := localEffects strict a outer inner n
  exact ⟨n,src,rfl,Option.some.inj (current.symm.trans hits),
    Datum.text.inj (Objects.Value.primitive.inj (Option.some.inj (prior.symm.trans unchanged))),
    calls.symm.trans len,reads⟩

theorem firstVerified {strict x y want t} (r : Runs strict (.first x y want) t) :
    ∃ n, decoded x n ∧ num n = num want ∧ t = globalWrite strict n := by
  obtain ⟨answer,h,run,ok⟩ := r
  obtain ⟨n,src⟩ := firstSource (x:=x) (xs:=[text y])
    (.next (vs:=[text x]) rfl (.next (vs:=[text y]) rfl .done)) run
  have eq := Option.some.inj ((beginEval_iff.mpr run).symm.trans (firstStored src y strict want))
  cases eq
  obtain ⟨eq,hits⟩ := confirmed ok
  exact ⟨n,src,Option.some.inj hits,eq.symm⟩

theorem exhaustedVerified {strict count t} (r : Runs strict (.exhausted count) t) :
    count = 1 ∧ t.extra.reads = 0 := by
  obtain ⟨answer,h,run,ok⟩ := r
  have eq := Option.some.inj ((beginEval_iff.mpr run).symm.trans (exhausted strict count))
  cases eq
  obtain ⟨eq,hit⟩ := confirmed ok
  cases eq
  exact ⟨hit.symm,rfl⟩

theorem errorVerified {strict t} (r : Runs strict .abrupt t) :
    let h := start strict {}
    let u := (h.allocate {prototype := some 17}).2
    Objects.Get uncallable u h.nodes.length (GeneratorMeta.key "constructor")
      (.object h.nodes.length) u.nodes.length (.normal (.object 8),t) := by
  obtain ⟨answer,h,run,ok⟩ := r
  have eq := Option.some.inj ((beginEval_iff.mpr run).symm.trans (missing strict))
  cases eq
  exact errorObserved ok

end JsProof.Test262.EvalArguments
