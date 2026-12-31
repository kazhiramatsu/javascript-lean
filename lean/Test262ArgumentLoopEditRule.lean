import Test262ArgumentLoopEditExecute

/-! No parameter map can appear in a zero-formal call. Sloppy and strict modes can differ at callee, but the ordinary edit at an unlinked index uses the same internal rules. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentLoopEdit
open Objects
open Values (Datum Text)
open DescriptorScripts (Statement)
open ArgumentScripts (Frame Steps)

def Tail (strict : Bool) (s t : Frame) : Body → Prop
  | .direct .. => t = s
  | .repeatAt c => Iterated strict c 0 s t

def Returns (strict : Bool) (b : Block) (t : Frame) :=
  ∃ s u, ArgumentScripts.Entered strict (entry b) s ∧ s.links = [] ∧
    Steps strict false s (prefixCode b.body) u ∧ Tail strict u t b.body ∧ t.id = s.id

theorem returns {strict b t} (ok : run strict b = some t) : Returns strict b t := by
  obtain ⟨u,started,r⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨s,entryOk,body⟩ := ArgumentScripts.invoke_iff.mp started
  refine ⟨s,u,entryOk,unlinked entryOk,body,?_⟩
  have kept := body.identity
  cases k : b.body with
  | direct =>
    rw [k] at r
    cases r
    exact ⟨rfl,kept⟩
  | repeatAt c =>
    rw [k] at r
    obtain ⟨_,limits,loop⟩ := Assign.bind_some_iff.mp r
    obtain ⟨stop,trigger⟩ := Bool.and_eq_true_iff.mp (guarded limits)
    have path := iterated loop (exact_bound stop) (exact_bound trigger) (Nat.zero_add _)
    exact ⟨path,path.identity.trans kept⟩

inductive Repeated (strict : Bool) (b : Block) : Nat → Prop where
  | stop (done : CountedLoop.compare i b.count = false) : Repeated strict b i
  | more (active : CountedLoop.compare i b.count = true)
      (each : Returns strict b t) (increment : CountedLoop.Increment i)
      (tail : Repeated strict b (i+1)) : Repeated strict b i

theorem repeated {strict b t} (invoked : Returns strict b t) (small : b.count ≤ 2^53)
    {i n} (intervalEnd : i + n = b.count) : Repeated strict b i := by
  induction n generalizing i with
  | zero =>
    change i = b.count at intervalEnd
    rw [intervalEnd]
    exact .stop (exact_stop small)
  | succ n ih =>
    obtain ⟨lt,tail⟩ := interval intervalEnd
    exact .more (exact_guard small lt) invoked (CountedLoop.exact_increment (Nat.le_trans lt small))
      (ih tail)

end JsProof.Test262.ArgumentLoopEdit
