import JModelMethodAttempt

/-!
Each action uses the selected method, not a catalog entry inferred from
the assertion. Deletion changes the heap observed by the next client.
The helper's failed trial write performs a readback in that same heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.MethodProfile
open Objects Test262 MethodFacts
open Properties (Table Method)
open Constructors (Library Path)
open Flow (Runs)
open Flow.ObjectEffect (require require_iff)
open PropertyComposition (Code seq seq_iff Invocation)

variable {sys : Flow.System (Heap Unit) Invocation Unit}
  {table : Table} {path : Path} {alias : String} {h t : Heap Unit}
  {now : Values.Number} {start : Nat} {entry : Method} {call : Calls Unit}

variable {trial : ObjectId} {action : Action}

def read (call : Calls Unit) (key : Key) (depth : Nat) (x : Objects.Value) : Code Unit :=
  Flow.ObjectEffect.normal
    (Flow.ObjectEffect.lift fun h => get call h 2 key (.object 2) depth) fun v =>
    require (Properties.same v x)

theorem read_iff {key : Key} {depth : Nat} {x : Objects.Value} :
    Runs sys (read call key depth x) h () t ↔ Get call h 2 key (.object 2) depth (.normal x,t) := by
  rw [read,Flow.ObjectEffect.normal_iff]
  constructor
  · rintro ⟨v,u,step,last⟩
    obtain ⟨ok,rfl⟩ := require_iff.mp last
    cases (Properties.same_iff v x).mp ok
    exact get_iff.mpr (Runs.action_iff.mp step)
  · intro ok
    exact ⟨x,t,Runs.action_iff.mpr (get_iff.mp ok),
      require_iff.mpr ⟨(Properties.same_iff _ _).mpr rfl,rfl⟩⟩

def perform (table : Table) (path : Path) (entry : Method) (call : Calls Unit)
    (trial : ObjectId) (now : Values.Number) (start : Nat) : Action → Code Unit
  | .prototype => read call prototypeKey 3 .undef
  | .construct a handler => caughtNew table path a handler now start
  | .assertThrows a => invoke table path a now start
  | .enumerate n => seq (require (decide (n = 0))) (PropertyComposition.nonEnumerable 2 lengthKey)
  | .remove => seq (PropertyComposition.remove 2 lengthKey) (PropertyComposition.missing 2 lengthKey)
  | .arity n => require (decide (entry.length = n))
  | .write expected => seq (require (decide (expected.getD entry.length = entry.length)))
      (PropertyComposition.writeProbe call 2 lengthKey (value entry) (.object trial) false)

def after (m : Method) : Action → Heap Unit
  | .remove => (projection m).setNode 2 ((fn m).erase lengthKey)
  | _ => projection m

def Executes (sys : Flow.System (Heap Unit) Invocation Unit)
    (table : Table) (path : Path) (entry : Method) (action : Action) : Prop :=
  ∀ call trial now start, Runs sys (perform table path entry call trial now start action)
    (projection entry) () (after entry action)

theorem execute (ok : action.Verified table path entry) :
    Executes sys table path entry action := by
  obtain ⟨node,own⟩ := materialized entry
  have data := own.trans (congrArg some (MethodFacts.descriptor entry))
  intro call trial now start
  cases action with
  | prototype => exact read_iff.mpr (ok call)
  | construct a handler => exact caught_iff.mpr ⟨ok.1 now start,ok.2,rfl⟩
  | assertThrows a => exact invoke_iff.mpr ⟨ok now start,rfl⟩
  | enumerate n =>
    exact seq_iff.mpr ⟨_,require_iff.mpr ⟨decide_eq_true ok.2,rfl⟩,
      (PropertyComposition.nonEnumerable_iff node data).mpr ⟨(ok.1 _ _ _ _ node own).2.1,rfl⟩⟩
  | remove =>
    obtain ⟨gone,last,missing⟩ := ok _ _ _ _ node own
    exact seq_iff.mpr ⟨_,PropertyComposition.remove_iff.mpr gone,
      PropertyComposition.missing_iff.mpr ⟨⟨_,last,missing⟩,rfl⟩⟩
  | arity n => exact require_iff.mpr ⟨decide_eq_true ok,rfl⟩
  | write expected =>
    exact seq_iff.mpr ⟨_,require_iff.mpr ⟨decide_eq_true ok.2,rfl⟩,
      (PropertyComposition.write_iff node data).mpr (ok.1 _ _ _ _ call trial node own).2.1⟩

def refuse : Calls Unit := fun _ _ _ h => (.typeError,h)

theorem observed (run : Executes sys table path entry action) :
    action.Verified table path entry := by
  cases action with
  | prototype => exact fun call => read_iff.mp (run call 0 .posZero 0)
  | construct a handler =>
    exact ⟨fun now start => (caught_iff.mp (run refuse 0 now start)).1,
      (caught_iff.mp (run refuse 0 .posZero 0)).2.1⟩
  | assertThrows a => exact fun now start => (invoke_iff.mp (run refuse 0 now start)).1
  | enumerate n =>
    obtain ⟨_,count,_⟩ := seq_iff.mp (run refuse 0 .posZero 0)
    exact ⟨hidden _,of_decide_eq_true (require_iff.mp count).1⟩
  | remove => exact deleted _
  | arity n => exact of_decide_eq_true (p:=entry.length = n) (require_iff.mp (run refuse 0 .posZero 0)).1
  | write expected =>
    obtain ⟨_,count,_⟩ := seq_iff.mp (run refuse 0 .posZero 0)
    exact ⟨unchanged _,of_decide_eq_true (require_iff.mp count).1⟩

end JsProof.JSCert.Registered.MethodProfile
