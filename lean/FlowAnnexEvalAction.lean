import FlowAnnexEvalBindings
import Test262AnnexEvalStep

/-!
Snapshots copy a value into a separate global data cell. Evaluation,
identity comparison and the assertion counter are distinct instructions.
Only successful comparisons advance the counter.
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


def source (home : Home) : Source → Plan V
  | .f => get home .f
  | .snapshot name => readGlobal name.spelling

theorem source_eq (home : Home) (target : Source) (s : State) :
    effect (source home target) s = (AnnexEval.read home s target).map (fun v => (v,s)) := by
  cases target with
  | f => exact get_eq ..
  | snapshot => exact readGlobal_eq ..

def evaluate (v : V) : Test → Plan V
  | .identity => .done v
  | .call => invoke v
  | .functionType =>
    match v with
    | .object i => .read fun s => insist (s.functions.role i).callable (.done (str "function"))
    | _ => .blocked "typeof requires a function here"

theorem evaluate_eq (s : State) (v : V) (test : Test) :
    effect (evaluate v test) s = (AnnexEval.evaluate s v test).map (fun result => (result,s)) := by
  cases test with
  | identity => rfl
  | call => exact invoke_eq ..
  | functionType =>
    cases v with
    | object i =>
      rw [evaluate,effect,AnnexEval.evaluate]
      cases (s.functions.role i).callable <;> rfl
    | _ => rfl

def count : Plan Unit := modify fun s => {s with checked := s.checked + 1}

def compare (home : Home) (q : Probe) : Plan Unit :=
  (source home q.source).bind fun v =>
    (evaluate v q.test).bind fun result => insist (Properties.same result q.expected.value) count

theorem compare_eq (home : Home) (q : Probe) (s : State) :
    store (compare home q) s = AnnexEval.compare home q s := by
  rw [compare,store_bind,source_eq,AnnexEval.compare]
  cases AnnexEval.read home s q.source with
  | none => rfl
  | some v =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [store_bind,evaluate_eq]
    cases AnnexEval.evaluate s v q.test with
    | none => rfl
    | some result =>
      dsimp only [Option.map,Bind.bind,Option.bind]
      cases Properties.same result q.expected.value <;> rfl

theorem compare_iff : Trace (compare home q) s () t ↔
    AnnexEval.Compared home q s ∧ t = {s with checked := s.checked + 1} := by
  rw [Trace,store_trace,compare_eq,AnnexEval.compare_iff]

def save (home : Home) (x : Slot) : Plan (Option V) :=
  (get home .f).bind fun v =>
    (globals.lift id (overwrite x.spelling v)).bind fun _ => .done (some v)

theorem save_eq (home : Home) (x : Slot) (s : State) :
    effect (save home x) s = AnnexEval.save home x s := by
  rw [save,sequence,get_eq,AnnexEval.save]
  cases AnnexEval.get s home .f with
  | none => rfl
  | some v =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [resume,lift_store,overwrite_eq]
    dsimp only [globals,projection]
    cases AnnexEval.overwrite s.globals x.spelling v <;> rfl

def step (home : Home) : Command → Plan (Option V)
  | .block b => (executeBlock home b).bind fun _ => .done (AnnexEval.blockValue b.form)
  | .declare _ => .done none
  | .variableF n => (write home .f (num n)).bind fun _ => .done none
  | .save name => save home name
  | .assertion q => (compare home q).bind fun _ => .done (some .undef)

theorem step_eq (home : Home) (cmd : Command) (s : State) :
    effect (step home cmd) s = AnnexEval.step home s cmd := by
  cases cmd with
  | block => rw [step,resume,executeBlock_eq];rfl
  | declare => rfl
  | variableF => rw [step,resume,write_eq];rfl
  | save => exact save_eq ..
  | assertion => rw [step,resume,compare_eq];rfl

theorem step_iff :
    Trace (step home cmd) s value t ↔ AnnexEval.Step home s cmd (value,t) := by
  rw [Trace,trace_iff,step_eq,AnnexEval.step_iff]

end JsProof.Test262.AnnexEvalComposition
