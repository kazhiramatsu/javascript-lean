import FlowAsyncEvalDefaultFrame
import Test262AsyncEvalDefaultInvoke

/-!
Call execution starts with a fresh parameter frame and an arbitrary
body counter. A rejected declaration leaves no assignment or iterator.
The successful arm writes the nested binding before either suspending
at generator creation or incrementing the entry counter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AsyncEvalDefaultComposition
open Flow.Linear
open AsyncEvalParams (Frame reserve assignSlot makeArguments)
open AsyncEvalDefault (Callable Declaration fillSlots place)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {f : Callable} {d : Declaration}
open AsyncEvalDefault (Effect Client Exit early continueCall invoke client)
variable {old : Nat} {p : AsyncEvalDefault.Program} {c : Client}


def seed (old : Nat) : Effect := ⟨old,none,false,false,.returned⟩

def abrupt (f : Callable) : Code Effect Unit :=
  modify fun s => {s with exit := if f.promise then .promise true else .thrown}

def normal (f : Callable) (d : Declaration) : Code Effect Unit :=
  (modify fun (s : Effect) =>
    {s with assigned := some (d.name,d.initial.getD .undef)}).bind fun _ =>
    if f.generator then modify fun s => {s with iteratorCreated := true, exit := .suspended}
    else modify fun s =>
      {s with counter := s.counter+1, bodyStarted := true,
              exit := if f.promise then .promise false else .returned}

def call (f : Callable) (d : Declaration) : Code Effect Unit :=
  (isolate [] ((prepare f).bind fun _ => gate d.name)).bind fun result =>
    if result.1 = .syntaxError then abrupt f else normal f d

theorem normal_eq (f : Callable) (d : Declaration) (old : Nat) :
    store (normal f d) (seed old) = some (continueCall f old d) := by
  unfold normal continueCall
  cases f.generator <;> rfl

theorem call_eq (f : Callable) (d : Declaration) (old : Nat) :
    store (call f d) (seed old) = some (invoke f old d) := by
  have found : effect ((prepare f).bind fun _ => gate d.name) [] =
      some (place f d.name,f.frame) := by
    rw [sequence,store_effect,prepare_eq]
    exact gate_eq f _
  rw [call,store_bind,isolate_eq,found,invoke]
  dsimp only [Option.map,Bind.bind,Option.bind]
  by_cases clash : place f d.name = .syntaxError
  · rw [ite_eq_left clash,ite_eq_left clash]; rfl
  · rw [ite_eq_right clash,ite_eq_right clash,normal_eq]

theorem call_iff {out : Effect} :
    Trace (call f d) (seed old) () out ↔ invoke f old d = out := by
  rw [Trace,store_trace,call_eq,Option.some.injEq]

theorem no_body {name : String} (valid : name ≠ "arguments") (bound : name ∈ f.names)
    (rhs : Option Values.Datum) (old : Nat) :
    Trace (call f ⟨name,rhs⟩) (seed old) () (early f old) :=
  call_iff.mpr (AsyncEvalDefault.skip_initializer _ _ _ valid bound _)

theorem assigned (legal : d.name ≠ "arguments") (fresh : d.name ∉ f.names) (old : Nat) :
    Trace (call f d) (seed old) () (continueCall f old d) :=
  call_iff.mpr (AsyncEvalDefault.fresh_call _ _ _ legal fresh)

def inspect (p : AsyncEvalDefault.Program) : Code Effect Client :=
  .read fun s =>
    let failed := match s.exit with
      | .thrown | .promise true => true
      | _ => false
    .done ⟨p.fn.promise,failed,decide (p.expected = AsyncEvalParams.Constructor.syntax),
      decide (s.counter = p.count)⟩

def observe (p : AsyncEvalDefault.Program) (d : Declaration) : Code Effect Client :=
  (call p.fn d).bind fun _ => inspect p

theorem observe_eq (p : AsyncEvalDefault.Program) (d : Declaration) :
    effect (observe p d) (seed 0) = some (client p d,invoke p.fn 0 d) := by
  rw [observe,sequence,store_effect,call_eq]; rfl

theorem observe_iff {r : Effect} :
    Trace (observe p d) (seed 0) c r ↔ client p d = c ∧ invoke p.fn 0 d = r := by
  rw [Trace,trace_iff,observe_eq,Option.some.injEq,Prod.mk.injEq]

end JsProof.Test262.AsyncEvalDefaultComposition
