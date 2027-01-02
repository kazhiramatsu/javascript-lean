import FlowClassStringLockedRead

/-! Run the helper probe against a real Set, read the value back,
    compare by SameValue, try a deletion and inspect the descriptor again. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringLocked.LockedFlow
open Objects
open Flow (Runs)
open Flow.Linear (Code effect sequence machine expectTrue fetch Confirms effect_of_implements)
open Flow.OrdinaryAccess (Dispatcher Dispatches)
open Flow.Linear.Query (Reads)
variable {S : Type} {h t : Heap S} {i : ObjectId} {k : Key} {v w : Objects.Value}

variable {call : Calls S} {fire : Dispatcher S Empty Empty}

theorem proved_iff : Proved h i k v w ↔ Locked h i k v ∧ v ≠ w := by
  refine ⟨?_,fun ⟨locked,diff⟩ => locked.verified diff⟩
  rintro ⟨locked,_,probes,_⟩
  refine ⟨locked,?_⟩
  let idle : Calls S := fun _ _ _ u => (.normal .undef,u)
  obtain ⟨u,z,_,read,observed,⟨no,_⟩|⟨_,eq⟩⟩ := probes idle
  · cases no
  cases eq
  cases Option.some.inj ((get_iff.mp read).symm.trans (get_iff.mp (locked.read idle)))
  intro hit
  have yes := (Properties.same_iff ..).mpr hit
  rw [yes] at observed
  cases observed

def attempt (fire : Dispatcher S Empty Empty) (i : ObjectId) (k : Key)
    (trial : Objects.Value) : Code (Heap S) Unit :=
  (Flow.OrdinaryAccess.set fire i k trial (.object i) 1).bind fun
  | .normal false =>
    (Flow.OrdinaryAccess.get fire i k (.object i) 1).bind fun
    | .normal seen => expectTrue (!Properties.same seen trial)
    | _ => .blocked "readback failed"
  | _ => .blocked "expected rejected assignment"

theorem attempt_iff (ok : Dispatches machine fire call) (locked : Locked h i k v) :
    Runs machine (attempt fire i k w) h () t ↔ v ≠ w ∧ t = h := by
  have first := Flow.Linear.runs_iff.mp ((Flow.OrdinaryAccess.set_iff ok ..).mpr
    (set_iff.mp (locked.write call w)))
  have second := Flow.Linear.runs_iff.mp ((Flow.OrdinaryAccess.get_iff ok ..).mpr
    (get_iff.mp (locked.read call)))
  rw [Flow.Linear.runs_iff,attempt,sequence,first]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,second]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [← Flow.Linear.runs_iff,(Confirms.test ..).run,Bool.not_eq_true',Bool.eq_false_iff,
    ne_eq,Properties.same_iff]

def probe (fire : Dispatcher S Empty Empty) (i : ObjectId) (k : Key)
    (old trial : Objects.Value) : Code (Heap S) Unit :=
  (data i k).bind fun v => (expectTrue (decide (v = old))).bind fun _ =>
  (attempt fire i k trial).bind fun _ =>
  (remove false i k).bind fun deleted =>
    (expectTrue (decide (deleted = .normal false))).bind fun _ =>
      (data i k).bind fun after => expectTrue (decide (after = old))

theorem probe_iff (ok : Dispatches machine fire call) :
    Runs machine (probe fire i k v w) h () t ↔ Proved h i k v w ∧ t = h := by
  rw [probe,proved_iff,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,next⟩
    obtain ⟨locked,rfl⟩ := data_iff.mp first
    obtain ⟨_,_,yes,rest⟩ := Runs.bind_iff.mp next
    obtain ⟨same,rfl⟩ := (Confirms.test ..).run.mp yes
    cases of_decide_eq_true same
    obtain ⟨_,_,wrote,rem⟩ := Runs.bind_iff.mp rest
    obtain ⟨diff,rfl⟩ := (attempt_iff ok locked).mp wrote
    obtain ⟨_,_,removed,after⟩ := Runs.bind_iff.mp rem
    cases Option.some.inj ((Flow.Linear.runs_iff.mp removed).symm.trans
      (Flow.Linear.runs_iff.mp (delete_modes locked).1))
    obtain ⟨_,_,seen,last⟩ := Runs.bind_iff.mp after
    obtain ⟨_,rfl⟩ := (Confirms.test ..).run.mp seen
    obtain ⟨_,_,got,done⟩ := Runs.bind_iff.mp last
    obtain ⟨_,rfl⟩ := data_iff.mp got
    exact ⟨⟨locked,diff⟩,((Confirms.test ..).run.mp done).2⟩
  rintro ⟨⟨locked,diff⟩,rfl⟩
  exact ⟨_,_,data_iff.mpr ⟨locked,rfl⟩,
    .bind ((Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩)
      (.bind ((attempt_iff ok locked).mpr ⟨diff,rfl⟩)
        (.bind (delete_modes locked).1
          (.bind ((Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩)
            (.bind (data_iff.mpr ⟨locked,rfl⟩)
              ((Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩)))))⟩

end JsProof.Test262.StringLocked.LockedFlow
