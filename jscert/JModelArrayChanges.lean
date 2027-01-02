import JModelArrayActions

/-!
A rejected update either already failed during preparation (zero
reservation) or has a reachable failing instruction. No result of
running the unexecuted suffix is required for the converse direction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ArrayActions
open Flow UpdateTrace
open Objects.ArrayUpdate (Request Executes)
open Objects.ArrayEdit (Ops Action)
variable {S : Type} {e : Ops S} {h t : Objects.Heap S} {jobs : List Action}
  {r : Objects.ArrayUpdate.Request} {n : Nat} {v : Objects.Value}

def Fault (e : Ops S) (h : Objects.Heap S) (jobs : List Action) (t : Objects.Heap S) :=
  ∃ pre a rest live, jobs = pre ++ a :: rest ∧ Series.Path (Change e) h pre live ∧
    VM.Trace Linear.expansion (VM.start (EditSchedule.action (ArrayMethods.edit e) a) live)
      (VM.start (.done .typeError) t)

theorem insensitive (fail : Fault e h jobs t) :
    ∃ pre a rest, jobs = pre ++ a :: rest ∧ ∀ xs,
      Walk e h (pre ++ a :: xs) ⟨.typeError,t,pre ++ [a]⟩ := by
  obtain ⟨pre,a,rest,live,rfl,path,head⟩ := fail
  refine ⟨pre,a,rest,rfl,fun xs => VM.execution_iff.mpr ?_⟩
  exact EditSchedule.failure (ArrayMethods.edit_ok (sys := Linear.machine) e)
    (VM.execution_iff.mp (edit_iff.mpr path)) (VM.execution_iff.mp head) (fun bad => nomatch bad) xs

def Rejected (e : Ops S) (h : Objects.Heap S) (r : Objects.ArrayUpdate.Request) (n : Nat) (t : Objects.Heap S) :=
  (Prepared e h r .typeError t ∧ n = 0) ∨ ∃ p u,
    Prepared e h r (.normal p) u ∧ p.script.length = n ∧ Fault e u p.script t

theorem rejected_iff : Rejected e h r n t ↔ Executes e h r (.typeError,t) n := by
  constructor
  · rintro (⟨bad,rfl⟩ | ⟨p,u,prepare,rfl,fail⟩)
    · exact .typeError (prepared_iff.mp bad)
    · obtain ⟨pre,a,rest,order,all⟩ := insensitive fail
      have steps := walk_iff.mp (all rest)
      rw [← order] at steps
      exact .ready (prepared_iff.mp prepare) steps
  · intro run
    generalize eq : (Objects.Completion.typeError,t) = out at run
    cases run with
    | typeError bad => cases eq; exact .inl ⟨prepared_iff.mpr bad,rfl⟩
    | thrown => cases eq
    | @ready u p tr prep steps =>
      obtain ⟨status,live,log⟩ := tr
      cases status with
      | normal | throwValue => cases eq
      | typeError =>
        cases eq
        obtain ⟨pre,a,rest,heap,order,_,before,hit,_⟩ :=
          stopped (walk_iff.mpr steps) (fun bad => nomatch bad)
        exact .inr ⟨p,u,prepared_iff.mpr prep,rfl,pre,a,rest,heap,order,edit_iff.mp before,hit⟩

theorem reservation (bad : Rejected e h r n t) : Exact e h r (.typeError,t) n :=
  exact_iff.mpr (rejected_iff.mp bad)

theorem early (bad : Rejected e h r 0 t) : Prepared e h r .typeError t := by
  rcases bad with ⟨abort,_⟩ | ⟨p,u,_,size,pre,a,rest,_,order,_⟩
  · exact abort
  · rw [order,List.length_append,List.length_cons,Nat.add_succ] at size
    cases size

def Normal (e : Ops S) (h : Objects.Heap S) (r : Objects.ArrayUpdate.Request) (n : Nat)
    (v : Objects.Value) (t : Objects.Heap S) :=
  ∃ p u, Prepared e h r (.normal p) u ∧ v = p.answer ∧
    Series.Path (Change e) u p.script t ∧ p.script.length = n

theorem normal_iff : Normal e h r n v t ↔ Executes e h r (.normal v,t) n := by
  constructor
  · rintro ⟨_,_,ready,rfl,path,rfl⟩
    exact .ready (prepared_iff.mp ready) (walk_iff.mp (edit_iff.mpr path))
  · intro ok
    obtain ⟨p,u,prep,ans,steps,size⟩ := Objects.ArrayUpdate.success ok
    exact ⟨p,u,prepared_iff.mpr prep,ans,edit_iff.mp (walk_iff.mpr steps),size⟩

end JsProof.JSCert.Registered.ArrayActions
