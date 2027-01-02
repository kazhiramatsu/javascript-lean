import FlowResizeIterationPhysical

/-! The requested rows determine how many steps to issue, while the
answers and original cursor for each step are returned by the VM.
A separate relation checks actual results, descriptors and decoded
observations against those rows. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeIteration
open IteratorResize
open Objects.Iteration
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Flow.Linear (Code machine isolate isolate_iff require require_iff)
open Flow (Runs)
variable {e : Element} {le : Bool} {p : IteratorResize.Plan}
  {s t : IteratorResize.State} {b c : Block} {w u : Level} {out : Answer}
  {x : Row} {z : Final} {exit : IteratorResize.Exit} {fuel : Nat}

inductive Journal where
  | final (before : Level) (reply : Objects.Completion Answer)
  | item (before : Level) (reply : Answer) (rest : Journal)

def drive (e : Element) (le : Bool) (p : IteratorResize.Plan) :
    List Row → Code Frame Journal
  | [] => .read fun w =>
    Flow.Linear.fetch (request p.region e le w.2.1 w.2.2) fun answer =>
      .done (.final w.2.2 answer)
  | x::xs => .read fun w => (advance e le p x).bind fun out =>
    (drive e le p xs).bind fun rest => .done (.item w.2.2 out rest)

inductive Reports (k : IteratorResize.Kind) : Nat → List Row → Journal → IteratorResize.Exit → Prop
  | failed {i : Nat} {w : Level} :
    w = here w.heap k i → Reports k i [] (.final w .typeError) .typeError
  | ended {i : Nat} {w : Level} :
    w = here w.heap k i →
    Reports k i [] (.final w (.normal (Indexed.finish layout (Indexed.stopped w)))) .complete
  | more {i : Nat} {w : Level} {x : Row} {ans : Answer}
      {rows : List Row} {j : Journal} {stop : IteratorResize.Exit} :
    w = here w.heap k i →
    ans.2 = here ans.2.heap w.cursor.kind (w.cursor.index+1) →
    (∃ h v, Objects.IteratorResult.Created h layout.object v false ans.1 ans.2.heap ∧
      Decoded ans.2.heap v x) →
    Reports k (i+1) rows j stop → Reports k i (x::rows) (.item w ans j) stop

variable {j : Journal} {xs : List Row} {v : Frame}

theorem last : DataViewFlow.Trace (drive e le p []) (s,b,w) j v ↔
    ∃ ans, request p.region e le b w = some ans ∧ j = .final w ans ∧ (s,b,w) = v := by
  rw [DataViewFlow.Trace,Flow.VM.execution_iff,drive,Runs.read_iff,Flow.Linear.fetch_runs]
  constructor
  · rintro ⟨ans,seen,done⟩; cases done; exact ⟨ans,seen,rfl,rfl⟩
  · rintro ⟨ans,seen,rfl,rfl⟩; exact ⟨ans,seen,.done⟩

theorem more : DataViewFlow.Trace (drive e le p (x::xs)) (s,b,w) j v ↔
    ∃ ans t c tail, request p.region e le b w = some (.normal ans) ∧
      Transfer e p (s.push x) b t c ∧
      DataViewFlow.Trace (drive e le p xs) (t,c,ans.2) tail v ∧ j = .item w ans tail := by
  rw [DataViewFlow.Trace,Flow.VM.execution_iff,drive,Runs.read_iff,Runs.bind_iff]
  constructor
  · rintro ⟨ans,⟨t,c,u⟩,issued,rest⟩
    obtain ⟨seen,move,rfl⟩ := advance_iff.mp issued
    obtain ⟨tail,_,ran,done⟩ := Runs.bind_iff.mp rest
    cases done
    exact ⟨ans,t,c,tail,seen,move,Flow.VM.execution_iff.mpr ran,rfl⟩
  · rintro ⟨ans,t,c,tail,seen,move,ran,rfl⟩
    exact ⟨ans,(t,c,ans.2),advance_iff.mpr ⟨seen,move,rfl⟩,
      Runs.bind_iff.mpr ⟨tail,_,Flow.VM.execution_iff.mp ran,.done⟩⟩

theorem after_transfer (moved : Transfer e p (s.push x) b t c) : t.index = s.index + 1 := by
  cases moved <;> rfl

end JsProof.Test262.ResizeIteration
