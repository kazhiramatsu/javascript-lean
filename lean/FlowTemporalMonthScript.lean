import FlowTemporalMonthBindings

/-!
Build the options, fixture data, bindings and both rows from the initial
world. The program has no argument for candidate intermediate states.
All choices of era-field support, setters and close callbacks produce
the same pair on the profile's live input domain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthComposition
open Objects Objects.Temporal Objects.Temporal.CalendarYear TemporalMonth
open GeneratorMeta (V key str ascii)
open ArrayCallback (indexValue)
open TopLevel (Env)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff bind_iff
  checkAt checkAt_iff path path_iff binding binding_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u z h : World S} {r : TemporalMonth.Realm} {p : TemporalMonth.Program}
  {strict era : Bool} {sys : Machine S} {row : Row} {i j k n m y a b tab : Nat}
  {ref : Option ObjectId} {e f d : Env} {o : Object} {x v : V}
variable {call : Calls S} {global : Object}
open Assign (indexKey)
variable {right left : V}
variable {tables : Tables}
open Iteration (Indexed.Cursor)
open Objects.Iteration Objects.Assignment


def program (strict : Bool) (p : TemporalMonth.Program) (r : TemporalMonth.Realm)
    (era : Bool) (call : Calls S) (hooks : Closing.Hooks S) : CodePair S Unit :=
  (Flow.Counter.right (TemporalWorld.allocate (options r))).bind fun id =>
  (Flow.Counter.right (setup r p call)).bind fun data =>
    Flow.Counter.seq (Flow.Counter.left (globals strict p id data)) <|
      outer strict r p data era call hooks

def Eval (strict : Bool) (p : TemporalMonth.Program) (r : TemporalMonth.Realm)
    (w : World S) (o : Object) (f : Env) (t : World S) :=
  ∀ era call hooks, Flow.Counter.Trace (program strict p r era call hooks) (⟨o,[]⟩,w) () (f,t)

def Post (strict : Bool) (p : TemporalMonth.Program) (r : TemporalMonth.Realm)
    (w : World S) (o : Object) (f : Env) (t : World S) :=
  let id := w.heap.nodes.length
  let env := reserved p o id
  let initial := w.push (options r) none
  ∃ start, Declarations strict p env start ∧ start.locals = env.locals ∧
    Outer strict p r start initial f t ∧ EndState strict p r start initial f t ∧
    (p.source = .computed → f.target.own year = none) ∧ w.extendsHeap t

theorem projection (post : Post strict p r w o f t) : Executed strict p r w o := by
  obtain ⟨start,decl,rest⟩ := post
  exact ⟨(fixed p _ o strict).1,w.heap.node_allocate _,start,f,t,decl,rest⟩

theorem canonical (strict : Bool) (live : Live r p w) (fresh : New o)
    (ok : Bounds p) (left : All p p.a) (right : All p p.b) :
    ∃ f t, Eval strict p r w o f t ∧ Post strict p r w o f t := by
  let id := w.heap.nodes.length
  let initial := w.push (options r) none
  obtain ⟨start,decl,vars,locals⟩ := declare p id fresh strict
  have ext := w.push_preserves (options r) none
  obtain ⟨data,x,y,u,material,seed⟩ := setup_run (live.keep ext) ok
  obtain ⟨f,t,op,state,rows⟩ := outer_run strict (live.keep ext) vars ok left right material
  refine ⟨f,t,?_,start,decl,locals,op,state,no_global_year fresh decl state,
    World.append ext state.kept⟩
  intro era call hooks
  unfold program
  exact Flow.Counter.bind_iff.mpr ⟨id,(⟨o,[]⟩,initial),Flow.Counter.right_iff.mpr
    ⟨rfl,trace_iff.mpr (TemporalWorld.allocate_iff.mpr ⟨rfl,rfl⟩)⟩,
    Flow.Counter.bind_iff.mpr ⟨data,(⟨o,[]⟩,u),Flow.Counter.right_iff.mpr ⟨rfl,seed call⟩,
      Flow.Counter.seq_iff.mpr ⟨(start,u),Flow.Counter.left_iff.mpr
        ⟨initialized ok (seed call) decl,rfl⟩,rows era call hooks⟩⟩⟩

theorem canonical_result {hooks : Closing.Hooks S} (live : Live r p w) (fresh : New o)
    (ok : Bounds p) (left : All p p.a) (right : All p p.b)
    (step : Flow.Counter.Trace (program strict p r era call hooks) (⟨o,[]⟩,w) () (f,t)) :
    Eval strict p r w o f t ∧ Post strict p r w o f t := by
  obtain ⟨g,u,run,post⟩ := canonical strict live fresh ok left right
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Flow.Counter.unique step (run era call hooks)).2
  exact ⟨run,post⟩

end JsProof.Test262.TemporalMonthComposition
