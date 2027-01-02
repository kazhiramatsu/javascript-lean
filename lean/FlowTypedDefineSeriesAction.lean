import FlowTypedDefineSeriesInput

/-! For each write, render the index, run the descriptor constructor and
then commit against the current backing store. Refusal still consumes the
descriptor input but leaves the logical cells in their previous order. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedDefineSeriesComposition
open TypedViewPlan TypedViewComposition TypedDefineSeries
open IteratorResize (Buffer Region Image)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Objects.Assign (indexKey)
open Flow.Linear (Code machine isolate isolate_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedSetStoreComposition (assertResult assert_iff)
variable {e : Element} {le : Bool} {b c : Block} {i v n : Nat} {s t : Buffer}
  {ctx : Context} {p : TypedDefineSeries.Program} {x : Slot} {r : Region}
open Objects.Properties (Hooks)
open Flow.Linear (require require_iff fetch fetch_runs)
variable {u : State} {success : Bool} {hooks : Hooks Unit} {op : Command}

def stepHeap (ctx : Context) (e : Element) (i v : Nat) (hooks : Hooks Unit) :
    Code State Unit :=
  (isolate (initial e v ctx.many) (prepare e i v ctx.many hooks)).bind fun _ => .done ()

theorem prepared (ok : Prepared e i v ctx.many) (hooks : Hooks Unit) :
    Trace (stepHeap ctx e i v hooks) u () u :=
  Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr ⟨((),_),_,
    isolate_iff.mpr ⟨Flow.VM.execution_iff.mp (ok hooks),rfl⟩,.done⟩)

def nextBuffer (r : Region) (i v : Nat) (s : Buffer) (success : Bool) : Buffer :=
  if success then IteratorStable.setCell s (r.offset+i) v else s

def put (ctx : Context) (e : Element) (le : Bool) (hooks : Hooks Unit)
    (x : Slot) (i v : Nat) (success : Bool) : Code State Unit :=
  fetch (locate ctx.layout x) fun r =>
    require (NumberText.render (.ofNat i) = some ((Nat.toDigits 10 i).map Char.toNat))
      ((stepHeap ctx e i v hooks).bind fun _ =>
        .read fun w =>
          (isolate w.2 (assertResult (commit x r e le i v) (response x success))).bind fun p =>
            require (success = true → (r.offset+i+1)*e.bytes ≤ w.2.size)
              (.write (nextBuffer r i v w.1 success,p.2) (.done ())))

def action (ctx : Context) (e : Element) (le : Bool) (hooks : Hooks Unit) :
    Command → Code State Unit
  | .change n => move e n
  | .observe xs => .read fun w => verify (observe (observer e le w.2) xs)
  | .put x i v .normal => put ctx e le hooks x i v true
  | .put x i v .typeError => put ctx e le hooks x i v false
  | .put _ _ _ .rangeError => .blocked "unexpected RangeError for an indexed definition"

theorem put_iff (atSlot : locate ctx.layout x = some r) (ok : Prepared e i v ctx.many)
    (changed : Changed x r e le b i v success c) :
    Trace (put ctx e le hooks x i v success) (s,b) () u ↔
      Converted i ∧ (success = true → (r.offset+i+1)*e.bytes ≤ b.size) ∧
      (nextBuffer r i v s success,preserve b c) = u := by
  have heap := prepared (u:=(s,b)) ok hooks
  have applyStep := assert_iff.mpr (committed changed)
  rw [Trace,Flow.VM.execution_iff,put,fetch_runs]
  constructor
  · rintro ⟨r',pos,ran⟩
    cases Option.some.inj (pos.symm.trans atSlot)
    obtain ⟨key,thenRun⟩ := require_iff.mp ran
    obtain ⟨⟨⟩,mid,phase,finish⟩ := Runs.bind_iff.mp thenRun
    have eq := (Flow.Linear.trace_iff.mp (Flow.VM.execution_iff.mpr phase)).symm.trans
      (Flow.Linear.trace_iff.mp heap)
    cases Option.some.inj eq
    obtain ⟨⟨⟨⟩,block⟩,_,effect,post⟩ := Runs.bind_iff.mp (Runs.read_iff.mp finish)
    obtain ⟨did,rfl⟩ := isolate_iff.mp effect
    have done := (Flow.Linear.trace_iff.mp (Flow.VM.execution_iff.mpr did)).symm.trans
      (Flow.Linear.trace_iff.mp applyStep)
    cases Option.some.inj done
    obtain ⟨bound,update⟩ := require_iff.mp post
    exact ⟨key,bound,(Runs.done_iff.mp (Runs.write_iff.mp update)).2⟩
  · rintro ⟨key,bound,rfl⟩
    exact ⟨r,atSlot,require_iff.mpr ⟨key,Runs.bind_iff.mpr
      ⟨(),_,Flow.VM.execution_iff.mp heap,.read (Runs.bind_iff.mpr
        ⟨((),preserve b c),_,isolate_iff.mpr ⟨Flow.VM.execution_iff.mp applyStep,rfl⟩,
          require_iff.mpr ⟨bound,.write .done⟩⟩)⟩⟩⟩

end JsProof.Test262.TypedDefineSeriesComposition
