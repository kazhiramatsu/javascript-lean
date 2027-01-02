import JModelFlatEach

/-!
Length conversion can fail before the mapper is called. The resulting
exception and heap then apply to every choice of depth and scan budget.
An accelerated sparse scan, in contrast, must produce a normal object and
a full FlattenIntoArray derivation before its prototype is inspected.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.FlatLike
open Test262 ArraySegment
open Test262.ArrayFlatLike
open IteratorCells (Memory)
open GeneratorMeta (unpack guarded)
variable {h z : Memory}

def fault (r : Reject) (i : Nat) (u : Memory) : Option Memory := do
  let (status,z) ← Objects.ArrayFlat.measure (r.fault.ops i) u i
  guard (decide (z.extra.bad = false))
  match status with
  | .typeError => guard (!r.harness)
  | .throwValue e => guard (r.harness && ArrayPrepare.freshError z e ArrayCopy.testProto)
  | .normal _ => none
  return z

def Caught (r : Reject) (i : Nat) (u z : Memory) :=
  ∃ result, z.extra.bad = false ∧ ArrayFlat.Agrees r.harness z result ∧
    ∀ width fuel, Objects.ArrayFlat.Executes (r.fault.ops i) width fuel u (request i) (result,z)

theorem caught {r i} (ok : fault r i h = some z) : Caught r i h z := by
  obtain ⟨⟨status,_⟩,measure,ok⟩ := unpack ok
  obtain ⟨_,good,ok⟩ := unpack ok
  cases status with
  | typeError =>
    obtain ⟨_,kind,ok⟩ := unpack ok
    cases ok
    refine ⟨.typeError,of_decide_eq_true (guarded good),ArrayFlat.caught (guarded kind),?_⟩
    intro width fuel
    apply Objects.ArrayFlat.invoke_iff.mp
    change Objects.ArrayFlat.start (r.fault.ops i) width fuel _ i h = _
    exact Objects.Outcome.error measure _
  | throwValue e =>
    obtain ⟨_,kind,ok⟩ := unpack ok
    cases ok
    refine ⟨.throwValue e,of_decide_eq_true (guarded good),ArrayFlat.caught (guarded kind),?_⟩
    intro width fuel
    apply Objects.ArrayFlat.invoke_iff.mp
    change Objects.ArrayFlat.start (r.fault.ops i) width fuel _ i h = _
    exact Objects.ArrayFlat.length_first measure
  | normal => cases ok

def rejected (r : Reject) : Part Memory :=
  atState fun h =>
    let (i,t) := r.fault.receiver h
    thenNext (update (fun _ => ArrayFlatLike.enter t) (fun _ => Entered t)
      (fun hit => entered hit)) (update (fault r i) (Caught r i) (fun hit => caught hit))

theorem rejected_iff {r} : (rejected r).seen h z ↔ Reject.Done h r z := by
  constructor
  · rintro ⟨u,enter,v,rest⟩; exact ⟨u,v,enter,rest⟩
  · rintro ⟨u,v,enter,rest⟩; exact ⟨u,enter,v,rest⟩

theorem rejected_run {r} : (rejected r).run h = Reject.run h r := rfl

def scan (m : Mapper) (a : ArrayFlatLike.Attempt) (i : Nat) : Part Memory :=
  FlatEach.returned
    (fun g => Objects.ArrayFlat.Gap.run (a.item.ops m i) Objects.Arrays.maxLength 1 g (request i))
    (fun g => Objects.ArrayFlat.Executes (a.item.ops m i) Objects.Arrays.maxLength 1 g (request i))
    (fun ok => Objects.ArrayFlat.Gap.sound (ordinary _ _ _) ok)
    (fun j => FlatEach.inspectArray j a.want)

def sparse (m : Mapper) (a : ArrayFlatLike.Attempt) : Part Memory :=
  thenNext (update a.before (fun h t => a.before h = some t) (fun ok => ok)) <|
    deliver (fun t => some (t.allocate a.item.receiver))
      (fun t i u => t.allocate a.item.receiver = (i,u)) (fun ok => Option.some.inj ok)
      fun i => thenNext FlatEach.entry (scan m a i)

theorem sparse_iff {m a} : (sparse m a).seen h z ↔ ArrayFlatLike.Attempt.Completed m h a z := by
  constructor
  · rintro ⟨t,first,i,u,alloc,g,entry,rest⟩
    obtain ⟨j,w,run,ok,seen⟩ := FlatEach.returned_iff.mp rest
    exact ⟨t,i,u,g,j,w,first,alloc,entry,run,ok,seen⟩
  · rintro ⟨t,i,u,g,j,w,first,alloc,entry,run,ok,seen⟩
    exact ⟨t,first,i,u,alloc,g,entry,FlatEach.returned_iff.mpr ⟨j,w,run,ok,seen⟩⟩

theorem sparse_run {m a} : (sparse m a).run h = ArrayFlatLike.Attempt.run m h a := by
  change (a.before h >>= fun t =>
    let (i,u) := t.allocate a.item.receiver
    ArrayFlatLike.enter u >>= (scan m a i).run) = _
  unfold ArrayFlatLike.Attempt.run
  cases a.before h with
  | none => rfl
  | some t =>
    dsimp only [Option.bind,bind,Bind.bind]
    cases ArrayFlatLike.enter (t.allocate a.item.receiver).2 with
    | none => rfl
    | some g => exact FlatEach.returned_run

def program : ArrayFlatLike.Program → Part Memory
  | .failures xs => series rejected xs
  | .sparse m xs => series (sparse m) xs

def eligible (helper : Bool) : ArrayFlatLike.Program → Prop
  | .failures _ => helper = false ∧ ArrayFlat.HasMethod initial true (Assignments.ascii "function")
  | .sparse _ _ => helper = true

theorem observations {helper p} :
    Passed helper p ↔ eligible helper p ∧ ∃ z, (program p).seen initial z := by
  cases p with
  | failures xs =>
    constructor
    · rintro ⟨mode,method,z,body⟩
      exact ⟨⟨mode,method⟩,z,(FlatEach.relation rejected_iff).mpr body⟩
    · rintro ⟨⟨mode,method⟩,z,body⟩
      exact ⟨mode,method,z,(FlatEach.relation rejected_iff).mp body⟩
  | sparse m xs =>
    exact and_congr_right fun _ => exists_congr fun _ => (FlatEach.relation sparse_iff).symm

def execute (h : Memory) : ArrayFlatLike.Program → Option Memory
  | .failures xs => runEach Reject.run h xs
  | .sparse m xs => runEach (ArrayFlatLike.Attempt.run m) h xs

theorem execution (p) : (program p).run h = execute h p := by
  cases p with
  | failures => exact FlatEach.runner rejected_run
  | sparse => exact FlatEach.runner sparse_run

theorem trace {p} : Trace (program p) h z ↔ execute h p = some z := by
  rw [trace_iff,execution]

theorem replay {helper} (p : ArrayFlatLike.Program) (ok : verify helper p = true) :
    Replay (some initial) (program p) := by
  have yes : (execute initial p).isSome = true := by
    cases p <;> exact (Bool.and_eq_true_iff.mp ok).2
  cases hit : execute initial p with
  | none => rw [hit] at yes; cases yes
  | some z =>
    have tr := trace.mpr hit
    exact ⟨_,_,rfl,tr,tr.retains⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {helper mode : Bool}
    {src : String} :
    Pass helper mode src ↔ Accepted sys w lexAll parse mode src
      (fun p => eligible helper p ∧ ∃ z, (program p).seen initial z) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => observations

end JsProof.JSCert.Registered.FlatLike
