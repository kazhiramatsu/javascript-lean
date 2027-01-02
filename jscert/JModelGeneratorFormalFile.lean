import JModelGeneratorFormalEntry

/-!
Keep the result identities and iterator in the output. The first request
reports the value. An optional second request checks the completion flag
and advances the same activation from its suspended store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.GeneratorParameter
open Test262 Objects GeneratorFormal
open GeneratorMeta (Store key flag num)
open Flow (Runs)
open GeneratorNext (memory)

def conclude (it : ObjectId) : Option Bool → Task (Option ObjectId)
  | none => .done none
  | some b => (advance it).bind fun i =>
    (inspect i (key "done") (flag b)).bind fun _ => .done (some i)

structure Output where
  iterator : ObjectId
  yielded : ObjectId
  finalResult : Option ObjectId

def program (p : GeneratorFormal.Program) : Task Output :=
  (openCall p).bind fun it => (advance it).bind fun i =>
  (inspect i (key "value") (num p.expected)).bind fun _ =>
  (conclude it p.done).bind fun j => .done ⟨it,i,j⟩

variable {it : ObjectId} {s t : GeneratorFormal.State} {b : Option Bool}
  {p : GeneratorFormal.Program} {o : Output} {j : Option ObjectId}
  {strict : Bool} {src : String}

def Tail (it : ObjectId) (s : GeneratorFormal.State) (j : Option ObjectId)
    (t : GeneratorFormal.State) : Option Bool → Prop
  | none => j = none ∧ s = t
  | some b => ∃ i, Stepped it s i t ∧
    (∀ call, Get call t.store i (key "done") (.object i) 12 (.normal (flag b),t.store)) ∧
    j = some i

theorem concluded : Runs sys (conclude it b) s j t ↔ Tail it s j t b := by
  cases b with
  | none =>
    rw [conclude,Runs.done_iff,Tail]
    exact and_congr eq_comm Iff.rfl
  | some b =>
    rw [conclude,Runs.bind_iff]
    constructor
    · rintro ⟨i,_,first,tail⟩
      obtain ⟨⟨⟩,_,read,last⟩ := Runs.bind_iff.mp tail
      obtain ⟨seen,rfl⟩ := inspected.mp read
      cases last
      exact ⟨_,next_iff.mp first,seen,rfl⟩
    · rintro ⟨_,step,read,rfl⟩
      exact ⟨_,_,next_iff.mpr step,Runs.bind_iff.mpr ⟨(),_,inspected.mpr ⟨read,rfl⟩,.done⟩⟩

theorem after_iff : (∃ j t, Tail it s j t b) ↔ After it s b := by
  cases b with
  | none => exact ⟨fun _ => trivial,fun _ => ⟨none,s,rfl,rfl⟩⟩
  | some b =>
    constructor
    · rintro ⟨_,_,i,st,done,_⟩; exact ⟨i,_,st,done⟩
    · rintro ⟨_,_,st,done⟩; exact ⟨_,_,_,st,done,rfl⟩

theorem session : Trace (program p) initial o t ↔
    ∃ b h u, define p.site = some b ∧ Matched b p.title ∧ iterator b = some (o.iterator,h) ∧
      Stepped o.iterator ⟨.start (compile p.formal),h⟩ o.yielded u ∧
      (∀ call, Get call u.store o.yielded (key "value") (.object o.yielded) 12
        (.normal (num p.expected),u.store)) ∧ Tail o.iterator u o.finalResult t p.done := by
  change Flow.VM.Trace sys.expand _ _ ↔ _
  rw [Flow.VM.execution_iff,program,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,setup,body⟩
    obtain ⟨_,_,made,title,allocated,rfl⟩ := started.mp setup
    obtain ⟨_,_,first,tail⟩ := Runs.bind_iff.mp body
    obtain ⟨⟨⟩,_,read,rest⟩ := Runs.bind_iff.mp tail
    obtain ⟨seen,rfl⟩ := inspected.mp read
    obtain ⟨_,_,again,last⟩ := Runs.bind_iff.mp rest
    cases last
    exact ⟨_,_,_,made,title,allocated,next_iff.mp first,seen,concluded.mp again⟩
  · rintro ⟨_,_,_,made,title,allocated,first,seen,again⟩
    exact ⟨_,_,started.mpr ⟨_,_,made,title,allocated,rfl⟩,Runs.bind_iff.mpr
      ⟨_,_,next_iff.mpr first,Runs.bind_iff.mpr
      ⟨(),_,inspected.mpr ⟨seen,rfl⟩,Runs.bind_iff.mpr
      ⟨_,_,concluded.mpr again,.done⟩⟩⟩⟩

def Completed (p : GeneratorFormal.Program) := ∃ o t, Trace (program p) initial o t

theorem completed : Completed p ↔ Passed p := by
  constructor
  · rintro ⟨o,t,done⟩
    obtain ⟨_,_,_,f,n,a,k,r,rest⟩ := session.mp done
    exact ⟨_,_,_,_,_,f,n,a,k,r,after_iff.mp ⟨_,_,rest⟩⟩
  · rintro ⟨b,it,h,i,u,f,n,a,k,r,rest⟩
    obtain ⟨j,t,final⟩ := after_iff.mpr rest
    exact ⟨⟨it,i,j⟩,t,session.mpr ⟨b,h,u,f,n,a,k,r,final⟩⟩

theorem yielded {h : Store} {f : Formal} {i : ObjectId}
    (run : Stepped it ⟨.start (compile f),h⟩ i t) :
    ∃ v, f.value = some v ∧ make h v false = (i,t.store) ∧ t.phase = .paused (resume f) := by
  have ran := GeneratorPause.observed_iff.mpr ((GeneratorPause.resumed_iff _).mp run.2)
  cases eq : f.value with
  | none =>
    unfold GeneratorPause.invoke at ran
    dsimp only [GeneratorPause.Stage.continueWith,compile] at ran
    rw [GeneratorControl.drive,host,eq] at ran
    cases ran
  | some v =>
    have success := first eq h Objects.Value.undef
    rw [success] at ran
    cases ran
    exact ⟨_,rfl,rfl,rfl⟩

theorem phases (run : Trace (program p) initial o t) :
    ∃ h v mid, p.formal.value = some v ∧ make h v false = (o.yielded,mid) ∧
    match p.done with
    | none => o.finalResult = none ∧ t = ⟨.paused (resume p.formal),mid⟩
    | some _ => ∃ i, o.finalResult = some i ∧ t.phase = .closed ∧
        make mid .undef true = (i,t.store) := by
  obtain ⟨_,h,⟨phase,store⟩,_,_,_,step,_,tail⟩ := session.mp run
  obtain ⟨v,value,eq,paused⟩ := yielded step
  change phase = _ at paused
  subst phase
  change make h v false = (o.yielded,store) at eq
  refine ⟨h,v,store,value,eq,?_⟩
  cases done : p.done with
  | none =>
    rw [done] at tail
    exact ⟨tail.1,tail.2.symm⟩
  | some flag =>
    rw [done] at tail
    obtain ⟨i,last,_,endId⟩ := tail
    have closed := GeneratorPause.observed_iff.mpr ((GeneratorPause.resumed_iff _).mp last.2)
    rw [second] at closed
    cases closed
    exact ⟨_,endId,rfl,rfl⟩

theorem file :
    Accepted sys initial lexAll parse strict src Completed ↔ GeneratorFormal.Pass strict src := by
  rw [accepted_iff,GeneratorFormal.Pass]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl completed)

end JsProof.JSCert.Registered.GeneratorParameter
