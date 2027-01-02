import JModelAsyncPrivateInvoke

/-!
Jointly initialize the class store and promise ledger. In the pair
case the second constructor sees all writes made by the first. Both
subscriptions exist before the first callback runs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.PrivateMethod
open Test262 AsyncMachine
open AsyncPrivateCall (Ledger Issued chain finish create fieldCall issue outerChecks)

variable {W : Type} {w : W} {p : AsyncPrivateCall.Program} {h : AsyncPrivateCall.World}
  {ctx : AsyncPrivateCall.Context} {s : Ledger}

def Dispatch (w : W) (p : AsyncPrivateCall.Program) (h : AsyncPrivateCall.World)
    (ctx : AsyncPrivateCall.Context) (s : Ledger) :=
  if p.form.methodBody then
    ∃ first a u second b t,
      Invoked w p .first h {} first a u ∧ Invoked w p .second first.world u second b t ∧
      first.c ≠ second.c ∧ ctx.world = second.world ∧ ctx.c = first.c ∧
      ctx.fn = first.fn ∧ ctx.fn = second.fn ∧
      Ends (observe fun x => outerChecks x first.c second.c) second.world ctx.fn second.world ∧
      Ends (modify fun q => chain q b) t () s
  else
    Changes w create h ctx.c ctx.world ∧
    Ends (observe fun x => fieldCall x ctx.c) ctx.world ctx.fn ctx.world ∧
    ∃ last t, Changes w (issue p .field) {} last t ∧ Ends (modify fun q => finish q last) t () s

theorem dispatch_iff : Dispatch w p h ctx s ↔ Issued p h ctx s := by
  rw [Dispatch,Issued]
  cases p.form.methodBody with
  | true =>
    refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => ?_
    rw [invoked_iff,invoked_iff,observe_iff,and_iff_left rfl,modify_iff]
  | false =>
    rw [ite_eq_right (by decide),ite_eq_right (by decide),changes_iff,observe_iff,and_iff_left rfl]
    refine and_congr_right fun _ => and_congr_right fun _ =>
      exists_congr fun _ => exists_congr fun _ => ?_
    rw [changes_iff,modify_iff]

def Entry (w : W) (p : AsyncPrivateCall.Program) (ctx : AsyncPrivateCall.Context) (s : Ledger) :=
  ∃ h, Ends (observe fun _ : W => AsyncPrivateCall.start p.form.methodBody) w h w ∧
    Dispatch w p h ctx s

theorem entry_iff : Entry w p ctx s ↔ AsyncPrivateCall.enter p = some (ctx,s) := by
  constructor
  · rintro ⟨h,start,dispatch⟩
    have issued := dispatch_iff.mp dispatch
    refine pack (observe_iff.mp start).1 ?_
    rw [Issued] at issued
    by_cases kind : p.form.methodBody = true
    · rw [ite_eq_left kind] at issued ⊢
      obtain ⟨_,_,_,_,_,_,one,two,distinct,world,c,first,second,check,done⟩ := issued
      refine pack one (pack two (pack (guarded distinct)
        (pack check (pack (guarded ⟨first,second⟩) (pack done ?_)))))
      rw [← world,← c]
      rfl
    · rw [ite_eq_right kind] at issued ⊢
      obtain ⟨made,field,_,_,call,done⟩ := issued
      exact pack made (pack field (pack call (pack done rfl)))
  · intro ok
    obtain ⟨u,start,issued⟩ := AsyncPrivateCall.entered ok
    exact ⟨u,observe_iff.mpr ⟨start,rfl⟩,dispatch_iff.mpr issued⟩

theorem initial (h : Entry w p ctx s) :
    AsyncPrivateCall.pending s = match p.form with
      | .method => [.compare .first,.compare .second]
      | .generator => [.unwrap .first,.unwrap .second]
      | _ => [.compare .field] :=
  AsyncPrivateCall.retained (entry_iff.mp h)

end JsProof.JSCert.Registered.PrivateMethod
