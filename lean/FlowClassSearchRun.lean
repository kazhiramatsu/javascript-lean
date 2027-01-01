import FlowClassSearchScan

/-! Tie the machine trace to Searches for every input heap and budget,
    including partial results and user exceptions during preparation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.IndexSearch
open Objects
open Objects.ArraySearch (Request Ops Query Method Trail Offset)
open ObjectEffect (Code next)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : Ops S}

def after (m : Methods S Q R) (fuel : Nat) : Objects.Completion (Query S) → Walk S Q R
  | .normal q => scan m q 0 fuel
  | .throwValue x => report (.throwValue x) []
  | .typeError => report .typeError []

def run (m : Methods S Q R) (ops : Ops S) (r : Request) (fuel : Nat) : Walk S Q R :=
  (prepare m ops r).bind (after m fuel)

theorem after_iff (ok : Models sys m ops) (fuel)
    {h t : Heap S} {r : Request} {a : Objects.Completion (Query S)}
    (prep : ArraySearch.prepare ops h r = some (a,t)) {out u} :
    Runs sys (after m fuel a) t out u ↔
      (match a with
       | .typeError => some (Trail.mk .typeError t [])
       | .throwValue x => some (Trail.mk (.throwValue x) t [])
       | .normal q => q.scan t 0 fuel).map receipt = some (out,u) := by
  cases a with
  | normal q =>
    have valid : Models sys m q.ops := by rw [(prepared prep).1]; exact ok
    exact scan_iff q valid 0 fuel
  | typeError | throwValue => exact report_iff _ _

theorem run_iff (ok : Models sys m ops) (r fuel) :
    Implements sys (run m ops r fuel) (fun h => (ArraySearch.run ops h r fuel).map receipt) := by
  intro h out u
  dsimp only
  rw [run,Runs.bind_iff,ArraySearch.run]
  constructor
  · rintro ⟨a,t,first,last⟩
    have prep := (prepare_iff ok r).mp first
    dsimp only at prep
    rw [prep]
    exact (after_iff ok fuel prep).mp last
  · cases prep : ArraySearch.prepare ops h r with
    | none => intro no; cases no
    | some pair =>
      obtain ⟨a,t⟩ := pair
      exact fun done => ⟨a,t,(prepare_iff ok r).mpr prep,(after_iff ok fuel prep).mpr done⟩

theorem visits {e : Expansion (Heap S) Q R} (ok : Models (plain e) m ops)
    {r fuel h out t} :
    VM.Trace e (VM.start (run m ops r fuel) h) (VM.start (.done out) t) ↔
      ArraySearch.Searches ops h r out ∧ out.keys.length ≤ fuel ∧ out.heap = t := by
  rw [Implements.trace (run_iff ok r fuel)]
  constructor
  · intro done
    obtain ⟨tr,ran,eq⟩ := Assign.map_some done
    cases eq
    obtain ⟨steps,room⟩ := ArraySearch.run_iff.mp ran
    exact ⟨steps,room,rfl⟩
  · rintro ⟨steps,room,rfl⟩
    rw [ArraySearch.run_iff.mpr ⟨steps,room⟩]
    rfl

def invoke (m : Methods S Q R) (ops : Ops S) (r : Request) (fuel : Nat) :
    Code S Q R Objects.Value :=
  (run m ops r fuel).bind fun tr => .done (tr.result.map (ArraySearch.answer r.method))

theorem invoke_iff (ok : Models sys m ops) (r fuel) :
    Implements sys (invoke m ops r fuel) (fun h => ArraySearch.invoke ops h r fuel) := by
  let answer := fun tr : Trail S => tr.result.map (ArraySearch.answer r.method)
  have end_ : ∀ tr, Implements sys (.done (answer tr)) (fun u => some (answer tr,u)) :=
    fun tr => Implements.done (answer tr)
  intro h a t
  dsimp only
  change Runs sys ((run m ops r fuel).bind fun tr => .done (answer tr)) h a t ↔ _
  rw [Implements.bind (run_iff ok r fuel) end_,Effect.sequence,ArraySearch.invoke]
  cases ArraySearch.run ops h r fuel <;> rfl

theorem invoked {e : Expansion (Heap S) Q R} (ok : Models (plain e) m ops)
    {r fuel h result t} :
    VM.Trace e (VM.start (invoke m ops r fuel) h) (VM.start (.done result) t) ↔
      ∃ tr, ArraySearch.Searches ops h r tr ∧ tr.keys.length ≤ fuel ∧
        (tr.result.map (ArraySearch.answer r.method),tr.heap) = (result,t) :=
  (Implements.trace (invoke_iff ok r fuel)).trans ArraySearch.invoke_iff

end JsProof.Flow.IndexSearch
