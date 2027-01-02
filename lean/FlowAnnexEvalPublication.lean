import FlowAnnexEvalEnvironment
import FlowGeneratorMetaCreate
import Test262AnnexEvalPublication

/-!
A declaration allocates its prototype and the function before recording
the return body. Only the selected arm copies this function's identity
from the lexical frame into the mutable binding. The copy leaves the
return table intact, so later calls use this same identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexEvalComposition
open Objects Flow.Linear
open GeneratorMeta (num str key)
open AnnexEval (V State Home Name Route Slot Literal Probe Command Block Test Source)
variable {p : AnnexEval.Program} {home : Home} {flag strict : Bool} {x : Name} {v : V}
  {i : ObjectId} {s t u : State} {b : Literal} {block : Block} {q : Probe} {cmd : Command}
  {cs xs ys : AnnexEval.Code} {names : List Name}
  {prior value : Option V} {route : Route}


def functions : Projection GeneratorMeta.World State :=
  projection State.functions (fun s w => {s with functions := w})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def allocate (b : Literal) : Plan ObjectId :=
  (functions.lift id (GeneratorMetaComposition.ordinary "f")).bind fun i =>
    .read fun s => .write {s with returns := (i,b)::s.returns} (.done i)

theorem allocate_eq (b : Literal) (s : State) :
    effect (allocate b) s = some (AnnexEval.allocate s b) := by
  rw [allocate,sequence,lift_eq,GeneratorMetaComposition.ordinary_eq];rfl

theorem fresh (done : Trace (allocate b) s i t) :
    i = s.functions.heap.nodes.length + 1 ∧ t.functions.heap.nodes.length = i + 1 ∧
      t.returns = (i,b) :: s.returns ∧ t.globals = s.globals ∧ t.locals = s.locals := by
  rw [Trace,trace_iff,allocate_eq,Option.some.injEq] at done
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj done
  dsimp only [AnnexEval.allocate,GeneratorMeta.World.ordinary,GeneratorMeta.World.fresh,
    Heap.allocate]
  rw [List.length_append,List.length_append,List.length_append]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def invoke (v : V) : Plan V :=
  match v with
  | .object i => .read fun s =>
    match s.functions.role i with
    | .ordinary => fetch (AnnexEval.lookup i s.returns) fun b => .done b.value
    | _ => .blocked "not an ordinary function"
  | _ => .blocked "object required"

theorem invoke_eq (v : V) (s : State) :
    effect (invoke v) s = (AnnexEval.invoke s v).map fun result => (result,s) := by
  cases v with
  | object i =>
    rw [invoke,effect,AnnexEval.invoke]
    cases s.functions.role i <;> first | rfl | cases AnnexEval.lookup i s.returns <;> rfl
  | _ => rfl

theorem callable (done : Trace (allocate b) s i t) :
    Trace (invoke (.object i)) t b.value t := by
  rw [Trace,trace_iff,allocate_eq,Option.some.injEq] at done
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj done
  rw [Trace,trace_iff,invoke_eq,AnnexEval.newly_callable]
  rfl

def publish (home : Home) (b : Literal) : Plan Unit :=
  (allocate b).bind fun i => write home .f (.object i)

theorem publish_eq (home : Home) (b : Literal) (s : State) :
    store (publish home b) s = AnnexEval.publish home b s := by
  rw [publish,store_continue (allocate_eq b s),write_eq]
  rfl

theorem publish_iff :
    Trace (publish home b) s () t ↔ AnnexEval.Installed home b s t := by
  rw [Trace,store_trace,publish_eq,AnnexEval.publish_iff]

def choose (c : AnnexEval.Control) : Plan Name :=
  match c with
  | .direct x => .done x
  | .branch test yes no => fetch (if test then yes else no) .done
  | .single _ none => .done .f
  | .single n (some m) => insist (GeneratorMeta.strict (num n) (num m)) (.done .f)

theorem choose_eq (c : AnnexEval.Control) (s : State) :
    effect (choose c) s = c.choose.map fun x => (x,s) := by
  cases c with
  | direct => rfl
  | branch test yes no => cases test <;> cases yes <;> cases no <;> rfl
  | single n m =>
    cases m with
    | none => rfl
    | some m =>
      rw [choose,AnnexEval.Control.choose]
      cases GeneratorMeta.strict (num n) (num m) <;> rfl

def enter (b : Literal) : Plan V :=
  (allocate b).bind fun i => .done (.object i)

theorem enter_eq (s : State) (b : Literal) :
    effect (enter b) s = some ((AnnexEval.enter s b).localF,(AnnexEval.enter s b).state) := by
  rw [enter,sequence,allocate_eq];rfl

def executeBlock (home : Home) (block : Block) : Plan Unit :=
  (choose block.form.control).bind fun
    | .f => (enter block.result).bind fun localF => write home .f localF
    | .alternate => .blocked "unsupported alternate declaration"

theorem executeBlock_eq (home : Home) (block : Block) (s : State) :
    store (executeBlock home block) s = AnnexEval.executeBlock home block s := by
  have selected : effect (choose block.form.control) s = some (.f,s) := by
    rw [choose_eq,← AnnexEval.Form.selected,AnnexEval.selects];rfl
  rw [executeBlock,store_continue selected,AnnexEval.executeBlock,AnnexEval.selects]
  dsimp only
  rw [store_continue (enter_eq s block.result),write_eq]

theorem copied (done : Trace (executeBlock home block) s () t) :
    Trace (get home .f) t (AnnexEval.enter s block.result).localF t ∧
    Trace (invoke (AnnexEval.enter s block.result).localF) t block.result.value t := by
  rw [Trace,store_trace,executeBlock_eq] at done
  obtain ⟨read,called⟩ := AnnexEval.copied done
  rw [Trace,Trace,trace_iff,trace_iff,get_eq,invoke_eq,read,called]
  exact ⟨rfl,rfl⟩

end JsProof.Test262.AnnexEvalComposition
