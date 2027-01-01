import FlowRegistry
import FlowForwardRules

/-! Contracts compose through both the call intrinsic and the actual
argument reads of apply. The precondition and postcondition refer to
the heap after collection. The caller regains its original stack. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow
open Forward (enabled active callId applyId)

variable {m : Module} {cs : Contracts} {s t u : World} {out : Reply} {id : Nat}
  {arg : Val} {xs : List Val} {c : Contract}

theorem Runs.native_iff {n : Nat} {name : String} {op : Module.Native}
    {receiver : Val} {args : List Val}
    (hit : Module.entryAt Module.nativeTable n = some (name,op)) :
    Runs (guarded m cs) (.send (.invoke (Module.builtin m n) receiver args)) s out t ↔
      ∃ w, Runs (guarded m cs) (Module.Native.execute m op receiver args)
        ⟨s.heap,[[]],receiver⟩ out w ∧ t = {s with heap := w.heap} := by
  obtain ⟨foreign,native⟩ := Module.native_hit m hit
  have yes : (guarded m cs).permit (.invoke (Module.builtin m n) receiver args) s := by
    change permit m cs (.invoke (Module.builtin m n) receiver args) s
    rw [permit,foreign]
    trivial
  rw [Runs.send_iff,and_iff_right yes]
  change Runs _ (expand m (.invoke (Module.builtin m n) receiver args)) _ _ _ ↔ _
  rw [expand,foreign,native]
  dsimp only
  rw [Act.enter,Runs.read_iff,Runs.write_iff,Runs.bind_iff]
  constructor
  · rintro ⟨v,w,ran,rest⟩
    obtain ⟨rfl,eq⟩ := Runs.done_iff.mp (Runs.write_iff.mp (Runs.read_iff.mp rest))
    exact ⟨w,ran,eq.symm⟩
  · rintro ⟨w,ran,rfl⟩
    exact ⟨_,_,ran,.read (.write .done)⟩

def Forward.context (s : World) (id : Nat) : World :=
  ⟨s.heap,[[]],.object id⟩

theorem Runs.call_iff (on : enabled m s.heap id = true) :
    Runs (guarded m cs) (.send (.invoke (callId m) (.object id) (arg::xs))) s out t ↔
      ∃ w, Runs (guarded m cs) (.send (.invoke id arg xs)) (Forward.context s id) out w ∧
        t = {s with heap := w.heap} := by
  rw [Forward.callId,Runs.native_iff (op := .call) (name := "call") rfl]
  apply exists_congr
  intro w
  apply and_congr_left
  intro _
  exact Forward.target_iff (s := Forward.context s id) (q := .call xs) on .done

theorem Runs.apply_iff {array : Val} (on : enabled m s.heap id = true)
    (got : Runs (guarded m cs) (Forward.collect (active m) (.apply array))
      (Forward.context s id) (.ok xs) u) :
    Runs (guarded m cs) (.send (.invoke (applyId m) (.object id) [arg,array])) s out t ↔
      ∃ w, Runs (guarded m cs) (.send (.invoke id arg xs)) u out w ∧
        t = {s with heap := w.heap} := by
  rw [Forward.applyId,Runs.native_iff (op := .apply) (name := "apply") rfl]
  apply exists_congr
  intro w
  apply and_congr_left
  intro _
  exact Forward.target_iff on got

theorem CallableMeets.callMethod (sat : CallableMeets m cs id c)
    (on : enabled m s.heap id = true) (pre : c.pre s.heap arg xs) :
    wp (guarded m cs) (.send (.invoke (callId m) (.object id) (arg::xs)))
      (c.ensures s arg xs) s := by
  obtain ⟨r,w,ran,post,_⟩ := sat (Forward.context s id) arg xs pre
  exact ⟨r,_,(Runs.call_iff on).mpr ⟨w,ran,rfl⟩,post,rfl,rfl⟩

theorem CallableMeets.applyMethod {array : Val} (sat : CallableMeets m cs id c)
    (on : enabled m s.heap id = true)
    (got : Runs (guarded m cs) (Forward.collect (active m) (.apply array))
      (Forward.context s id) (.ok xs) u)
    (pre : c.pre u.heap arg xs) :
    wp (guarded m cs) (.send (.invoke (applyId m) (.object id) [arg,array]))
      (c.ensures {s with heap := u.heap} arg xs) s := by
  obtain ⟨r,w,ran,post,_⟩ := sat u arg xs pre
  exact ⟨r,_,(Runs.apply_iff on got).mpr ⟨w,ran,rfl⟩,post,rfl,rfl⟩

theorem Forward.apply_required {array : Val} {fn : Decl}
    (found : Module.functionAt m id = some fn) (listed : contractAt cs id = some c)
    (named : c.name = fn.name)
    (got : Runs (guarded m cs) (collect (active m) (.apply array))
      (context s id) (.ok xs) u)
    (ran : Runs (guarded m cs) (.send (.invoke (applyId m) (.object id) [arg,array])) s out t) :
    c.pre u.heap arg xs := by
  have on : enabled m s.heap id = true := by
    apply Module.static_callable
    rw [Module.callableAt,found]
    rfl
  obtain ⟨_,called,_⟩ := (Runs.apply_iff on got).mp ran
  exact (permit_iff found listed named).mp (Runs.send_iff.mp called).1

end JsProof.Flow
