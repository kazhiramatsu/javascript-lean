import JModelIteratorReturn

/-!
Ordinary IteratorClose validates object results when completion was normal. Disposal discards successful results. A pending throw keeps priority during IteratorClose and both algorithms retain every callback write.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorReturn
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment
open Assignment.Closing (Hooks returnKey)
open Flow.Linear (Code effect sequence continue_eq)
open KeyedConstruction (read read_eq dispatch)
variable {S A : Type} {ops : Hooks S} {i : ObjectId} {h t : Heap S}

def close (ops : Hooks S) (i : ObjectId) (prior : Objects.Completion A) :
    Code (Heap S) (Objects.Completion A) :=
  (invoke ops i).bind fun r => .read fun t => .done (Closing.finish prior (r,t)).1

def dispose (ops : Hooks S) (i : ObjectId) : Code (Heap S) Result :=
  (invoke ops i).bind fun r => .read fun t =>
    .done (Outcome.map (fun _ => Objects.Value.undef) (r,t)).1

theorem close_eq (ops : Hooks S) (i : ObjectId) (prior : Objects.Completion A) (h : Heap S) :
    effect (close ops i prior) h = Closing.close ops h i prior := by
  rw [close,sequence,invoke_eq,Closing.close]
  cases Objects.get ops.call h i returnKey (.object i) h.nodes.length <;> rfl

theorem dispose_eq (ops : Hooks S) (i : ObjectId) (h : Heap S) :
    effect (dispose ops i) h = Iteration.Dispose.run ops h i := by
  rw [dispose,sequence,invoke_eq,Iteration.Dispose.run]
  cases Objects.get ops.call h i returnKey (.object i) h.nodes.length <;> rfl

theorem close_iff {prior r : Objects.Completion A} :
    Ends (close ops i prior) h r t ↔ Closing.Closed ops h i prior (r,t) := by
  rw [relation,Flow.Linear.runs_iff,close_eq,Closing.close_iff]

theorem dispose_iff {r : Result} :
    Ends (dispose ops i) h r t ↔ Iteration.Dispose.Disposed ops h i (r,t) := by
  rw [relation,Flow.Linear.runs_iff,dispose_eq,Iteration.Dispose.run_iff]

theorem pending {r : Returned} (seen : Ends (invoke ops i) h r t) (e : Objects.Value) :
    Ends (close (A:=A) ops i (.throwValue e)) h (.throwValue e) t :=
  AsyncMachine.bind.mpr ⟨r,t,seen,relation.mpr (.read .done)⟩

theorem primitive {d : Values.Datum}
    (seen : Ends (invoke ops i) h (.normal (some (.primitive d))) t) (a : A) :
    Ends (close ops i (.normal a)) h .typeError t ∧ Ends (dispose ops i) h (.normal .undef) t :=
  ⟨AsyncMachine.bind.mpr ⟨_,_,seen,relation.mpr (.read .done)⟩,
    AsyncMachine.bind.mpr ⟨_,_,seen,relation.mpr (.read .done)⟩⟩

theorem abrupt {e : Objects.Value} (seen : Ends (invoke ops i) h (.throwValue e) t) (a : A) :
    Ends (close ops i (.normal a)) h (.throwValue e) t ∧ Ends (dispose ops i) h (.throwValue e) t :=
  ⟨AsyncMachine.bind.mpr ⟨_,_,seen,relation.mpr (.read .done)⟩,
    AsyncMachine.bind.mpr ⟨_,_,seen,relation.mpr (.read .done)⟩⟩

end JsProof.JSCert.Registered.IteratorReturn
