import FlowFrameInputs

/-! A call captures the holder and method before the explicit receiver,
closure and extra arguments. The scanner enters the closure selected by
these evaluations for every invocation that actually occurs. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.FrameComposition
open FrameScripts hiding Flow Runs
open Flow.Linear (Code effect sequence fetch insist require lookup_eq continue_eq)
open Objects.ArrayCallback (Invocation Event boolean truth)
open Flow.Linear (ask ask_eq)
open Flow.Callback.Entry (Account Change includeHeap)
abbrev MachineCode (A : Type) := Flow.Callback.Entry.Code FrameScripts.State Closure A

abbrev Request := Objects.ArrayCallback.Request

def receiver (c : Call) (i : Objects.ObjectId) : Code Realm V :=
  match c.explicit with
  | none => .done (.object i)
  | some value => input value

theorem receiver_eq (c : Call) (i : Objects.ObjectId) (h : Realm) :
    effect (receiver c i) h = c.receiver i h := by
  rw [receiver,Call.receiver]
  cases c.explicit with
  | none => rfl
  | some => exact input_eq _ _

def request (fs : Table) (c : Call) : Code Realm (Request × Closure) :=
  (input c.holder).bind fun
    | .object i => .read fun owner =>
      fetch (FrameScripts.read owner i (key c.method)) fun
      | .object method => require (method = slot c.method) <|
        (receiver c i).bind fun self =>
          (resolve fs c.callback).bind fun fn =>
            (operands c.extra).bind fun args =>
              let r : Request := ⟨c.method,self,.object fn.id,args.head?⟩
              insist (r.method.folds || supportedThis (r.extra.getD .undef)) (.done (r,fn))
      | _ => .blocked "unknown array method"
    | _ => .blocked "missing method holder"

theorem unpair {A B C : Type} {x : Option A}
    {k : A → Option B} {f : A → Option C} {g : C → B}
    (law : ∀ a, k a = (f a).map g) : (x >>= k) = (x >>= f).map g := by
  cases x with
  | none => rfl
  | some a => exact law a

theorem request_eq (fs : Table) (c : Call) (h : Realm) :
    effect (request fs c) h = (c.request fs h).map fun (r,fn,t) => ((r,fn),t) := by
  rw [request,sequence,input_eq,Call.request]
  apply unpair; rintro ⟨x,owner⟩
  cases x with
  | object i =>
    dsimp only
    rw [effect,Flow.Linear.lookup]
    apply unpair; intro m
    cases m with
    | object j =>
      dsimp only
      rw [Flow.Linear.require_eq]
      apply unpair; intro
      rw [sequence,receiver_eq]
      apply unpair; rintro ⟨v,t⟩
      rw [sequence,resolve_eq]
      apply unpair; rintro ⟨fn,u⟩
      rw [sequence,operands_eq]
      apply unpair; rintro ⟨args,z⟩
      dsimp only
      rw [Flow.Linear.test]
      apply unpair; intro; rfl
    | _ => rfl
  | _ => rfl

def invoke (strict : Bool) (fs : Table) (c : Call) :
    MachineCode (Objects.Completion V) :=
  (includeHeap (request fs c)).bind fun (r,fn) =>
    Flow.Callback.Entry.invoke fn (ops strict fn) r SearchScripts.budget

theorem invoke_exact (strict : Bool) (fs : Table) (c : Call) (h : Realm) :
    Account (run strict) h (invoke strict fs c) (c.eval strict fs h) := by
  have stages : c.eval strict fs h = (effect (request fs c) h >>= fun ((r,fn),u) =>
      Objects.ArrayCallback.invoke (ops strict fn) u r SearchScripts.budget) := by
    rw [Call.eval,request_eq]
    rcases c.request fs h with _|⟨r,fn,u⟩ <;> rfl
  rw [invoke,stages]
  apply Account.bind (Account.localStep rfl)
  rintro ⟨r,fn⟩ u
  exact Account.invoke (implemented strict fn) _ _

theorem invoke_iff {strict : Bool} {fs : Table} {c : Call} {h t : Realm}
    {out : Objects.Completion V} (log : List Event) :
    (∃ seen, Flow.Runs (Flow.Callback.Entry.machine (run strict))
       (invoke strict fs c) ⟨h,log⟩ out ⟨t,seen⟩) ↔ Invoked strict fs h c (out,t) :=
  (invoke_exact _ _ _ _ log _ _).trans FrameScripts.call_iff

end JsProof.Test262.FrameComposition
