import JModelArrayJoinBorrow

/-!
Keep the resize inside the normal continuation of separator conversion.
An unsuccessful resize cannot enter the scan. This is a borrowed Array
join, so the saved bound comes from the pre-conversion length accessor.
The indexed reader itself is backed by the post-conversion bytes.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.BorrowedJoin
open Objects Test262
open Values (Text)
open TypedArrays (Witness Element)
open Resizable (Block)
open ArrayJoinGrowth (ops Executed)
open TypedJoinGrowth (Case)
open TypedJoinGrowthComposition (Resized)
open TypedResizeComposition (adjust)
open TypedJoinDetach (source initial changed)
open TypedArrayIndex (Snapshot)
open Flow.Linear (Code effect machine isolate isolate_eq sequence continue_eq)
open Flow.ObjectEffect (next continueWith)
open Flow.JoinSchedule (scan)
open DataViewFlow (Trace)
variable {e : Element} {le : Bool} {c : Case} {b : Block}
  {w : Witness} {a : Snapshot} {s result : Text} {n fuel cost : Nat}
  {out : Objects.Completion Text} {t : Heap Nat}

def drive (c : Case) (e : Element) (le : Bool) (fuel : Nat) :=
  let w := c.shape.before e
  let start := c.shape.block e
  next (capture w (c.shape.post e le start) c.separator) fun p =>
    (isolate start (adjust 0 (c.shape.target*e.bytes) true)).bind fun resized =>
      if resized.1 then scan (methods w (c.shape.post e le resized.2) c.separator) p 0 [] fuel
      else .blocked "resize refused"

theorem drive_effect (resize : Resized c e b) (le : Bool) (fuel : Nat) (h : Heap Nat) :
    effect (drive c e le fuel) h =
      effect (Flow.JoinSchedule.invoke
        (methods (c.shape.before e) (c.shape.post e le b) c.separator)
        (.object (c.shape.before e).id) source fuel) h := by
  rw [Resized,Trace,Flow.Linear.trace_iff] at resize
  unfold drive Flow.JoinSchedule.invoke next
  dsimp only
  rw [sequence,independent _ _ (c.shape.post e le b),sequence]
  apply continue_eq
  rintro ⟨answer,t⟩
  cases answer with
  | normal p =>
    dsimp only [continueWith]
    rw [sequence,isolate_eq,resize]
    rfl
  | _ => rfl

def Runs (w : Witness) (a : Snapshot) (s : Text) (result : Outcome Nat Text) (cost : Nat) :=
  ArrayJoin.Executes (ops w a s) initial (.object w.id) source result cost

theorem trace (resize : Resized c e b) :
    Trace (drive c e le fuel) initial out t ↔
      ∃ work, Runs (c.shape.before e) (c.shape.post e le b) c.separator (out,t) work ∧
        work ≤ fuel := by
  rw [Trace,Flow.Linear.trace_iff,drive_effect resize,← Flow.Linear.trace_iff]
  exact Flow.JoinSchedule.trace (models ..)

theorem saved (captured : Captured w a s n) (ran : Runs w a s (.normal result,changed) cost) :
    cost = n ∧
      ∃ units, ArrayJoin.Picks (ops w a s) w.id changed 0 units changed ∧ units.length = n ∧
        result = ArrayJoin.render s 0 [] units := by
  obtain ⟨p,h,units,setup,steps,len,time,joined⟩ := ArrayJoin.normal_result ran
  cases Option.some.inj (setup.symm.trans (captured_iff.mp captured).2)
  exact ⟨time,units,steps,len,joined⟩

theorem unique (captured : Captured w a s n)
    (ran : Runs w a s (.normal result,changed) cost) {next work}
    (other : Runs w a s next work) :
    next = (.normal result,changed) ∧ work = n := by
  cases ArrayJoin.Executes.deterministic other ran
  exact ⟨rfl,(saved captured other).1⟩

def Joins (c : Case) (e : Element) (le : Bool) (b : Block) :=
  let w := c.shape.before e
  let a := c.shape.post e le b
  w.id = a.record.id ∧ w.view = a.record.view ∧
    Captured w a c.separator c.shape.size ∧
    Trace (drive c e le c.shape.size) initial (.normal c.expected) changed

theorem joins_iff (resize : Resized c e b) :
    Joins c e le b ↔ Executed (c.shape.before e) (c.shape.post e le b)
      c.separator c.expected c.shape.size := by
  unfold Joins Executed
  dsimp only
  rw [trace resize]
  constructor
  · rintro ⟨id,view,len,work,ran,_⟩
    have clock := (saved len ran).1
    subst work
    exact ⟨id,view,(captured_iff.mp len).1,(captured_iff.mp len).2,ran,
      fun _ _ other => unique len ran other⟩
  · rintro ⟨id,view,get,prep,call,_⟩
    exact ⟨id,view,captured_iff.mpr ⟨get,prep⟩,_,call,Nat.le_refl _⟩

theorem exact_budget (resize : Resized c e b) (ok : Joins c e le b) :
    Trace (drive c e le fuel) initial out t ↔
      out = .normal c.expected ∧ t = changed ∧ c.shape.size ≤ fuel := by
  obtain ⟨_,_,_,_,run,only⟩ := (joins_iff resize).mp ok
  rw [trace resize]
  constructor
  · rintro ⟨n,step,room⟩
    obtain ⟨eq,rfl⟩ := only _ _ step
    exact ⟨(Prod.mk.inj eq).1,(Prod.mk.inj eq).2,room⟩
  · rintro ⟨rfl,rfl,room⟩
    exact ⟨_,run,room⟩

end JsProof.JSCert.Registered.BorrowedJoin
