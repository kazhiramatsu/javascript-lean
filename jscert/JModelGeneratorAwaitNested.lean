import JModelGeneratorAwaitGlobal

/-!
Enter the nested synchronous body only after the promise is allocated.
Its assignment to the permanent global completes before settlement.
The generator variant first allocates the suspended receiver and looks
up next. The store at this point still holds the earlier global value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AwaitBinding
open Test262 GeneratorAwait Flow.Linear AsyncMachine
open GeneratorMeta (V)
open GeneratorInvocation (allocate deliver)

def enterBody {S : Type} (star : Bool) (work : Code (Objects.Heap S) Unit) :=
  if star then allocate.bind fun a =>
    (GeneratorInvocation.lookup a).bind fun _ => work.bind fun _ => deliver
  else work

theorem invoke_iff {S : Type} {star : Bool} {work : Code (Objects.Heap S) Unit}
    {f : GeneratorEnter.Body S} {s t : Objects.Heap S}
    (model : ∀ u z, Ends work u () z ↔ f u = some z) :
    Ends (enterBody star work) s () t ↔ GeneratorEnter.run star f s = some t := by
  rw [← GeneratorInvocation.result,enterBody,GeneratorInvocation.invoke]
  have same (h u : Objects.Heap S) (x : Unit) :
      Ends work h x u ↔ Ends (AsyncMachine.modify f) h x u := by
    cases x; rw [modify_iff,model]
  cases star with
  | false => exact same _ _ _
  | true =>
    rw [ite_eq_left rfl,ite_eq_left rfl,AsyncMachine.bind,AsyncMachine.bind]
    refine exists_congr fun _ => exists_congr fun _ => and_congr Iff.rfl ?_
    rw [AsyncMachine.bind,AsyncMachine.bind]
    refine exists_congr fun _ => exists_congr fun _ => and_congr Iff.rfl ?_
    rw [AsyncMachine.bind,AsyncMachine.bind]
    exact exists_congr fun x => exists_congr fun _ => and_congr (same _ _ x) Iff.rfl

def work (strict : Bool) (v : V) : Task Unit :=
  .read fun h => .write (LiteralMethod.record h .body) (put strict "await" v)

theorem worked (strict : Bool) (v : V) (s t : GeneratorAwait.World) :
    Ends (work strict v) s () t ↔ body strict v s = some t := by
  rw [work,relation,Flow.Runs.read_iff,Flow.Runs.write_iff,← relation]
  exact put_iff

def start : Task Unit :=
  emit fun h => ((),{h with extra := {h.extra with promises := h.extra.promises.alloc}})

def invoke (star strict : Bool) (v : V) : Task Unit :=
  (enterBody star (work strict v)).bind fun _ => AsyncMachine.modify fulfill

variable {star strict : Bool} {v : V} {t : GeneratorAwait.World}

theorem invoked : Ends (invoke star strict v) pending () t ↔ nested star strict v = some t := by
  rw [invoke,AsyncMachine.bind,nested]
  constructor
  · rintro ⟨⟨⟩,_,first,finish⟩
    exact GeneratorMeta.repack ((invoke_iff (worked strict v)).mp first) (modify_iff.mp finish)
  · intro ok
    obtain ⟨_,first,last⟩ := GeneratorMeta.unpack ok
    exact ⟨(),_,(invoke_iff (worked strict v)).mpr first,modify_iff.mpr last⟩

theorem order (ok : Ends (invoke star strict v) pending () t) :
    pending.extra.promises.lookup declared.extra.promises.fresh = some (.pending []) ∧
    readGlobal (if star then (GeneratorEnter.stage pending).h else pending) = some .undef ∧
    ∃ mid, GeneratorEnter.Ran (body strict v) pending star mid ∧
      Ends (AsyncMachine.modify fulfill) mid () t := by
  obtain ⟨mid,run,finish⟩ := GeneratorAwait.resume (invoked.mp ok)
  exact ⟨(prior star).2,(prior star).1,mid,run,modify_iff.mpr finish⟩

end JsProof.JSCert.Registered.AwaitBinding
