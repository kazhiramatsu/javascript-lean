import JModelIteratorInputsReceive

/-!
Arguments are evaluated only after receiver lookup. Bound calls prepend their stored arguments and ignore the outer receiver. All three styles enter the same guarded iterator driver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorInputVM
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorPlan (Method staticRead)
open GeneratorMeta (V key)
open Iteration.Guard (Context Limit)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}
open IteratorInputs (Atom Request Wanted Statement first second hooks)
open IteratorApply (heap demand demand_iff dispatch dispatch_iff)
open IteratorPlan (iterProto)
variable {q : Request} {s u z : IteratorApply.Env} {v : V} {xs : List V}
def args (q : Request) : Code IteratorApply.Env (List V) :=
  match q.arg with
  | none => .done []
  | some exp => (demand exp).bind fun
    | .normal v => .done (v :: q.seed.toList.map Objects.Value.primitive)
    | _ => .blocked "argument evaluation failed before application"

theorem args_eq (q : Request) (s : IteratorApply.Env) :
    effect (args q) s = IteratorInputs.args s q := by
  rw [args,IteratorInputs.args]
  cases q.arg with
  | none => rfl
  | some exp =>
    dsimp only
    rw [sequence,IteratorApply.demand_eq]
    apply continue_eq
    rintro ⟨exit,_⟩
    cases exit <;> rfl

theorem args_iff : Ends (args q) s xs u ↔ IteratorInputs.args s q = some (xs,u) := by
  rw [relation,Flow.Linear.runs_iff,args_eq]

def call (m : Method) (self : V) (xs : List V) :=
  dispatch IteratorInputs.context 4 m self (first xs) (second xs)

def forward (m : Method) (b : BoundForward.Binding) (actuals : List V) :=
  call m b.receiver (b.args ++ actuals)

theorem forward_eq (m : Method) (b : BoundForward.Binding) (actuals : List V)
    (outer : V) (h : Memory) :
    effect (forward m b actuals) h =
      b.invoke (IteratorInputs.call m) h outer actuals :=
  IteratorApply.dispatch_eq _ _ _ _ _ _ _

def invokeMethod (q : Request) (self : V) (xs : List V) :=
  match q.style with
  | .bound => forward q.method ⟨q.method.id,self,xs⟩ []
  | .direct | .explicitCall => call q.method self xs

theorem method_eq (q : Request) (self : V) (xs : List V) (h : Memory) :
    effect (invokeMethod q self xs) h = IteratorInputs.apply q h self xs := by
  rw [invokeMethod,IteratorInputs.apply]
  cases q.style with
  | bound => exact forward_eq _ _ _ .undef _
  | direct | explicitCall => exact IteratorApply.dispatch_eq _ _ _ _ _ _ _

theorem method_iff :
    Ends (invokeMethod q self xs) h result t ↔
      IteratorInputs.Dispatched IteratorInputs.context 4 q.method h self (first xs) (second xs)
        (result,t) := by
  rw [invokeMethod]
  cases q.style with
  | bound =>
    dsimp only [forward]
    rw [List.append_nil]
    exact dispatch_iff
  | direct | explicitCall => exact dispatch_iff

end JsProof.JSCert.Registered.IteratorInputVM
