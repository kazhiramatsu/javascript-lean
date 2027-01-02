import JModelNumberResolve

/-!
Resolve a method and evaluate the argument expression before testing the
receiver. If the receiver fails the brand check, the argument allocation
survives even though conversion is skipped. The next statement sees that
exact world on both normal and caught paths.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.NumberMethod
open Test262 Test262.NumberFormat Values
open ObjectBox (World State Brand put)
open GeneratorMeta (V key flag num)
open AssignmentProperty (Layout)
open Flow (Runs)
open Flow.Linear (Code machine fetch fetching insisting require require_iff)
variable {h t u z : World} {self param : V} {x : Option Number} {m : Method}
  {out : Reply} {converted : ConvertedValue} {arg : Argument} {req : Request}
  {cls : Option Layout} {cmd : NumberFormat.Command} {xs ys cs : List NumberFormat.Command}
variable {ops : Handler}

def perform (ops : Handler) (req : Request) : Code World Reply :=
  (resolve req).bind fun self =>
  (evaluate req.arg).bind fun v => applyTo req.method self v (convert ops v)

theorem perform_iff (model : Flow.Coercion.Models machine ops operations) :
    Runs machine (perform ops req) h out z ↔ Performed h req out z := by
  rw [perform,Runs.bind_iff]
  constructor
  · rintro ⟨self,t,recv,rest⟩
    obtain ⟨v,u,ev,call⟩ := Runs.bind_iff.mp rest
    exact ⟨self,t,v,u,resolve_iff.mp recv,evaluated.mp ev,(call_iff model).mp call⟩
  · rintro ⟨self,t,v,u,recv,ev,call⟩
    exact ⟨self,t,resolve_iff.mpr recv,Runs.bind_iff.mpr
      ⟨v,u,evaluated.mpr ev,(call_iff model).mpr call⟩⟩

theorem deny (recv : Resolved h req self t) (ev : Evaluated t param u req.arg)
    (bad : validReceiver u self = none) (ops : Handler) :
    Runs machine (perform ops req) h (.error .typeError) u := by
  rw [perform,Runs.bind_iff]
  exact ⟨self,t,resolve_iff.mpr recv,Runs.bind_iff.mpr
    ⟨param,u,evaluated.mpr ev,(refused bad _).mpr ⟨rfl,rfl⟩⟩⟩

theorem retain_argument {form : Form}
    (recv : Resolved h req self t) (item : req.arg = .object form)
    (bad : validReceiver (t.allocate form.descriptor).2 self = none) (ops : Handler) :
    Runs machine (perform ops req) h (.error .typeError) (t.allocate form.descriptor).2 := by
  refine deny (param := .object (t.allocate form.descriptor).1) recv ?_ bad ops
  rw [item,← eval_iff,NumberFormat.eval]

theorem thrown {e : NumberFormat.Fault} {n : Number} (recv : Resolved h req self t)
    (ev : Evaluated t param u req.arg) (valid : ThisNumber u self n)
    (accepts : req.method ≠ .toString) (present : param ≠ .undef)
    (failure : Coerced u param (.error e) z) :
    Runs machine (perform hooks req) h (.error e) z := by
  rw [perform,Runs.bind_iff]
  exact ⟨self,t,resolve_iff.mpr recv,Runs.bind_iff.mpr ⟨param,u,evaluated.mpr ev,
    conversion_error (receiver_iff.mpr valid) accepts present ((converted_iff hooks_ok).mpr failure)⟩⟩

theorem returned {s : Values.Text}
    (ran : Runs machine (perform hooks req) h (.ok s) z) :
    ∃ self t v u n k a, Resolved h req self t ∧ Evaluated t v u req.arg ∧
      ThisNumber u self n ∧ Prepared u (some n) v a z ∧
      Planned req.method (some n) a (.ok k) ∧ k.Valid ∧ Spells k s n := by
  obtain ⟨self,t,recv,rest⟩ := Runs.bind_iff.mp ran
  obtain ⟨v,u,ev,call⟩ := Runs.bind_iff.mp rest
  obtain ⟨n,k,a,valid,info⟩ := string call
  exact ⟨self,t,v,u,n,k,a,resolve_iff.mp recv,evaluated.mp ev,receiver_iff.mp valid,info⟩

end JsProof.JSCert.Registered.NumberMethod
