import FlowResizeAttemptPair

/-! Typed methods visit every captured index and record both possible
destination conversions. The first resize outcome selects which marker
is visible to the second call. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeAttempts
open IteratorAttempt
open IteratorResizeCallback (Memory)
open Objects.ArrayCallback (Trail Invocation)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Flow.Callback
open Flow.Linear (Code effect require require_iff)
open Flow (Runs)
variable {q : Request} {env : IteratorAttempt.Assignments} {z w : Trail Source}
  {u v : Trail TypedRABAttempt.State} {a b other shrunk : Bool}
open TypedArrayFactoryComposition (required)
open TypedRABAttempt (resultEnv checkResult check_result_iff small)
variable {p : TypedRABAttempt.Program}

def typedChecks (q : Request) (other shrunk : Bool) (env : IteratorAttempt.Assignments)
    (z : Trail TypedRABAttempt.State) : Code Unit Unit :=
  let xs := z.heap.extra.output.reverse
  require (0 < z.heap.extra.indices.length) <|
  require (z.heap.extra.indices.length = q.size ∧ z.events.length = q.size) <|
  require (q.method = .map → xs.length = q.size) <|
  require (xs.all small = true) <|
  require (columns env z.events 0 q.call.assertions.arguments = true) <|
    match z.result with
    | .normal value =>
      let test (f : Bool) := checkResult q (resultEnv other shrunk f env) xs value f q.call.assertions.result
      require (test false = true) (require (test true = true) (.done ()))
    | _ => .blocked "abrupt typed attempt"

def typedProgram (other shrunk : Bool) :
    Batch.Program (Request × IteratorAttempt.Assignments) TypedRABAttempt.State Request where
  body := typed
  start c := TypedRABAttempt.before c.1
  call c :=
    let m := TypedRABAttempt.machine c.1
    Typed.walk c.1 (TypedRABAttempt.read c.1) m m.loop.begin 0 m.length
  check c := typedChecks c.1 other shrunk c.2

theorem typed_iff (bound : q.size ≤ 3) : Batch.Accepted (typedProgram other shrunk) (q,env) u ↔
    TypedRABAttempt.Verified q other shrunk env u := by
  have room : (TypedRABAttempt.machine q).length ≤ Objects.Arrays.maxLength :=
    Nat.le_trans bound (by decide)
  change Typed.Trace typed q (TypedRABAttempt.read q) (TypedRABAttempt.machine q)
    (TypedRABAttempt.before q) u ∧
    DataViewFlow.Trace (typedChecks q other shrunk env u) () () () ↔ _
  rw [Typed.run_iff (typed_ok q) room,typedChecks]
  dsimp only
  rw [required,required,required,required,required,columns_iff]
  constructor
  · rintro ⟨ran,tried,visits,all,cells,args,checked⟩
    refine ⟨ran,tried,visits,all,cells,args,?_⟩
    cases ret : u.result <;> rw [ret] at checked
    · obtain ⟨f,t,_⟩ := (required.mp checked).imp_right required.mp
      refine ⟨_,rfl,?_⟩
      intro float; cases float
      · exact check_result_iff.mp f
      · exact check_result_iff.mp t
    · cases Flow.VM.execution_iff.mp checked
    · cases Flow.VM.execution_iff.mp checked
  · intro ok
    obtain ⟨value,ret,sat⟩ := ok.answer
    refine ⟨ok.path,ok.attempted,ok.visitedAll,ok.span,ok.cells,ok.arguments,?_⟩
    rw [ret]
    exact required.mpr ⟨check_result_iff.mpr (sat false),
      required.mpr ⟨check_result_iff.mpr (sat true),.refl⟩⟩

def TypedRun (p : TypedRABAttempt.Program) (a b : Bool) (env : IteratorAttempt.Assignments)
    (z w : Trail TypedRABAttempt.State) :=
  Pair (typedProgram p.setup.layout.second a) (p.first a) (p.second a b) env z w

theorem typed_run (ok : Ready p.core) :
    TypedRun p a b env u v ↔ TypedRABAttempt.Success p a b env u v := by
  have bound : (p.second a b u).size ≤ 3 := ok.size a b (TypedRABAttempt.afterCall u)
  rw [TypedRun,pair_iff,typed_iff (q:=p.first a) (Nat.le_refl _),typed_iff bound]
  exact ⟨fun ⟨sel,one,kept,two⟩ => ⟨sel,one,kept,two⟩,
    fun old => ⟨old.selected,old.shrink,old.inherited,old.grow⟩⟩

end JsProof.Test262.ResizeAttempts
