import JModelIteratorInputsStart

/-!
A direct call looks up the method after evaluating its receiver. The call and bind forms must first resolve the intrinsic on the fixed prototype.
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
def slot (i : ObjectId) (m : Method) : Code Memory Unit :=
  .read fun h => insist (IteratorInputs.intrinsicAt h i m) (.done ())

theorem slot_iff :
    Ends (slot i m) h () t ↔
      staticRead h i (key m.label) = some (.object m.id) ∧ h = t := by
  rw [slot,relation,Flow.Runs.read_iff,← relation,AsyncMachine.checked,relation,Flow.Runs.done_iff,
    and_iff_right rfl,IteratorInputs.intrinsicAt,decide_eq_true_iff]

def access (call : Calls Cell) (i : ObjectId) (m : Method) (h : Memory) :=
  IteratorApply.Read call h i (key m.label) (.object m.id)

theorem slot_get (call : Calls Cell) (found : Ends (slot i m) h () t) :
    access call i m h ∧ h = t :=
  ⟨IteratorApply.read_iff.mpr (IteratorPlan.static_get (slot_iff.mp found).1 call),
    (slot_iff.mp found).2⟩

def receive (q : Request) : Code IteratorApply.Env (Objects.Completion V) :=
  match q.style with
  | .direct => (demand q.receiver).bind fun
    | .normal (.object i) => .read fun s => insist (IteratorInputs.intrinsicAt s.heap i q.method)
      (.done (.normal (.object i)))
    | _ => .blocked "method access requires an object receiver"
  | .explicitCall | .bound => .read fun s =>
    insist (IteratorInputs.intrinsicAt s.heap iterProto q.method) (demand q.receiver)

theorem receive_eq (q : Request) (s : IteratorApply.Env) :
    effect (receive q) s = IteratorInputs.receive s q := by
  rw [receive,IteratorInputs.receive]
  cases q.style with
  | direct =>
    dsimp only
    rw [sequence,IteratorApply.demand_eq]
    apply continue_eq
    rintro ⟨exit,t⟩
    cases exit with
    | normal v =>
      cases v with
      | object => dsimp only; rw [effect,Flow.Linear.test]; rfl
      | _ => rfl
    | _ => rfl
  | explicitCall | bound =>
    dsimp only
    rw [effect,Flow.Linear.test]
    apply continue_eq
    rintro ⟨⟩
    exact IteratorApply.demand_eq _ _

def Received (s : IteratorApply.Env) (q : Request) (r : IteratorInputs.Result) :=
  Ends (demand q.receiver) s r.1 r.2 ∧
    match q.style with
    | .direct => ∃ i, r.1 = .normal (.object i) ∧ access hooks.call i q.method r.2.heap
    | .bound | .explicitCall => access hooks.call iterProto q.method s.heap

theorem received_iff {out : IteratorInputs.Result} :
    Received s q out ↔ IteratorInputs.Received s q out := by
  refine and_congr demand_iff ?_
  cases q.style with
  | direct => exact exists_congr fun _ => and_congr Iff.rfl IteratorApply.read_iff
  | explicitCall | bound => exact IteratorApply.read_iff

theorem checked (ran : Ends (receive q) s result u) : Received s q (result,u) := by
  rw [relation,Flow.Linear.runs_iff,receive_eq] at ran
  exact received_iff.mpr (IteratorInputs.received ran)

end JsProof.JSCert.Registered.IteratorInputVM
