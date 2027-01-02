import FlowClassStringRawPrepare

/-! A unit of budget starts an indexed read. An abrupt read or conversion returns its own terminal heap without requiring budget for the unseen suffix. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.RawSchedule
open Objects
open Values (Text)
open ObjectEffect (Code next chain)
open Effect (Implements)
open JoinSchedule (Methods Models measure measure_iff add)
variable {S Q R : Type} {sys : System (Heap S) Q R}
  {m : Methods S Q R} {ops : StringRaw.Ops S}

def scan (m : Methods S Q R) (i k : Nat) (args : List Objects.Value) (a : Text) :
    Nat → Nat → Code S Q R Text
  | 0,_ => .done (.normal a)
  | _+1,0 => .blocked "String.raw step budget exhausted"
  | n+1,fuel+1 =>
    next (advance m i k n args a) fun b => scan m i (k+1) args.tail b n fuel
termination_by structural _ fuel => fuel

theorem scan_iff (ok : Models sys m ops) (i k args a n fuel) :
    Implements sys (scan m i k args a n fuel)
      (fun h => StringRaw.scan ops i h k args a n fuel) := by
  induction fuel generalizing k args a n with
  | zero =>
    cases n with
    | zero => exact Implements.done _
    | succ n => exact Implements.blocked _
  | succ fuel ih =>
    cases n with
    | zero => exact Implements.done _
    | succ n =>
      intro h out t
      dsimp only
      rw [scan,StringRaw.scan]
      exact chain (advance_iff ok i k n args a)
        (g := fun b h => StringRaw.scan ops i h (k+1) args.tail b n fuel)
        (k := fun b => scan m i (k+1) args.tail b n fuel)
        (fun b => ih (k+1) args.tail b n)

theorem trace_iff (ok : Models sys m ops) {i k args a n fuel h out t} :
    Runs sys (scan m i k args a n fuel) h out t ↔
      ∃ work, StringRaw.Visits ops i h k args a n (out,t) work ∧ work ≤ fuel :=
  (scan_iff ok i k args a n fuel).trans StringRaw.scan_iff

theorem stop (ok : Models sys m ops) {h i k n args a e t}
    (bad : StringRaw.Advanced ops h i k n args a (.throwValue e,t)) (fuel : Nat) :
    Runs sys (scan m i k args a (n+1) (fuel+1)) h (.throwValue e) t :=
  (trace_iff ok).mpr ⟨1,.thrown bad,Nat.succ_le_succ (Nat.zero_le _)⟩

def invoke (m : Methods S Q R) (template : Objects.Value) (args : List Objects.Value)
    (fuel : Nat) : Code S Q R Text :=
  next (prepare m template) fun p => scan m p.source 0 args [] p.count fuel

theorem invoke_iff (ok : Models sys m ops) (template args fuel) :
    Implements sys (invoke m template args fuel)
      (fun h => StringRaw.invoke ops h template args fuel) :=
  chain (prepare_iff ok template) fun p => scan_iff ok p.source 0 args [] p.count fuel

theorem executed (ok : Models sys m ops) {template args fuel h out t} :
    Runs sys (invoke m template args fuel) h out t ↔
      ∃ work, StringRaw.Executes ops h template args (out,t) work ∧ work ≤ fuel :=
  (invoke_iff ok template args fuel).trans StringRaw.invoke_iff

end JsProof.Flow.RawSchedule
