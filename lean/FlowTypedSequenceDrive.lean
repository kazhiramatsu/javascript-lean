import FlowTypedSequencePort

/-! A common VM loop for typed-array constructors and static methods.
The budget bounds the number of frames. Exhaustion does not produce a
JavaScript result. A finite derivation supplies its own sufficient budget. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.TypedSequence
open Linear (Code effect machine emit fetch sequence)
open Objects (ObjectId Key Heap)
open Objects.TypedArrays.Static (Context Frame End Phase Ops Operation Action)
open Objects.TypedArrays
open Objects.Assignment.Closing (Hooks)
open Objects.Iteration (Record Move)
open Test262.TypedIntrinsic (read read_iff dispatch dispatches)
variable {S A : Type} {h t : Heap S} {ops : Ops S} {hooks : Hooks S}
  {ctx : Context} {p q : Frame} {out : End S} {i : ObjectId} {fuel : Nat}

abbrev Step (S : Type) := Frame → Code (Heap S) Frame
abbrev Transition (S : Type) := Heap S → Frame → Option (Frame × Heap S)
abbrev Evaluator (S : Type) := Nat → Heap S → Frame → Option (End S)

def drive (next : Step S) : Nat → Frame → Code (Heap S) (Phase × Objects.Completion Objects.Value)
  | 0,_ => .blocked "frame budget exhausted"
  | n+1,current => match Static.stopped current with
    | some stop => .done stop
    | none => (next current).bind (drive next n)

def Bounded (next : Step S) (n : Nat) (h : Heap S) (p : Frame) (out : End S) :=
  VM.Trace Linear.expansion (VM.start (drive next n p) h)
    (VM.start (.done (out.phase,out.status)) out.heap)

def Execution (next : Step S) (h : Heap S) (p : Frame) (out : End S) :=
  ∃ n, Bounded next n h p out

structure Implements (next : Step S) (act : Transition S) (run : Evaluator S) : Prop where
  one : ∀ p h, effect (next p) h = act h p
  empty : ∀ h p, run 0 h p = none
  more : ∀ n h p, run (n+1) h p =
    match Static.stopped p with
    | some (site,status) => some ⟨site,status,h⟩
    | none => (act h p).bind fun pair => run n pair.2 pair.1

variable {next : Step S} {act : Transition S} {run : Evaluator S}
  {port : Port S}

theorem bounded_iff (ok : Implements next act run) :
    Bounded next fuel h p out ↔ run fuel h p = some out := by
  rw [Bounded,Linear.trace_iff]
  induction fuel generalizing h p with
  | zero => rw [drive,effect,ok.empty]; constructor <;> intro eq <;> cases eq
  | succ n ih =>
    rw [drive,ok.more]
    cases stopped : Static.stopped p with
    | some stop =>
      obtain ⟨phase,status⟩ := stop
      cases out
      constructor <;> intro hit <;> cases hit <;> rfl
    | none =>
      dsimp only
      rw [sequence,ok.one]
      cases act h p with
      | none => constructor <;> intro eq <;> cases eq
      | some pair => exact ih

theorem execution_iff (ok : Implements next act run) :
    Execution next h p out ↔ ∃ n, run n h p = some out :=
  ⟨fun ⟨n,b⟩ => ⟨n,(bounded_iff ok).mp b⟩,fun ⟨n,b⟩ => ⟨n,(bounded_iff ok).mpr b⟩⟩

theorem exact_static (ok : Models port ops) (ctx : Context) :
    Implements (tick port ctx ops) (Static.tick ctx ops) (Static.run ctx ops) :=
  ⟨tick_effect ok ctx,fun _ _ => rfl,fun _ _ _ => rfl⟩

theorem static_iff (ok : Models port ops) :
    Execution (tick port ctx ops) h p out ↔ Static.Runs ctx ops h p out := by
  rw [execution_iff (exact_static ok ctx)]
  constructor
  · exact fun ⟨_,bounded⟩ => Static.sound bounded
  · intro steps
    obtain ⟨n,all⟩ := steps.complete
    exact ⟨n,all n (Nat.le_refl _)⟩

theorem standard_iff :
    Execution (tick (standard ops) ctx ops) h p out ↔ Static.Runs ctx ops h p out :=
  static_iff (standard_models ops)

end JsProof.Flow.TypedSequence
