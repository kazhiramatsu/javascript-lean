import FlowBlockMissingBody
import FlowAnnexIterationPull

/-!
The read of xx raises before any continuation, including the eval
call. The inner catch tests the thrown object's direct prototype after
reading the constructor's actual "prototype" property in that realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BlockMissingComposition
open Flow.Linear
open GeneratorMeta (V key num flag)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store unique)
open BlockBindings (restore catcher initial)
open BlockBindingsComposition (load load_eq run run_iff checkValue checkValue_eq catchEntry)
open BlockMissing (Frame enter escaped checked probe errorAt protectedBlock pending finalState)
open EvalStrictness (ctor proto errorObject)
variable {s t u : Frame} {p : BlockMissing.Program} {strict : Bool} {v : V}

abbrev Tail := V → Code Frame EvalResult.Completion

def argument (strict : Bool) (k : Tail) : Code Frame EvalResult.Completion :=
  (BlockBindingsComposition.env.lift id
    (EvalLexicalComposition.observe strict false "xx")).bind fun
  | .normal value => k value
  | abrupt => .done abrupt

theorem skipped (strict p) (k : Tail) :
    let s := checked strict p
    Trace (argument strict k) s (.thrown (errorAt s).1) (errorAt s).2 := by
  dsimp only
  refine bind_iff.mpr ⟨.thrown (errorAt (checked strict p)).1,
    (errorAt (checked strict p)).2,?_,done_iff.mpr ⟨rfl,rfl⟩⟩
  rw [Trace,lift_trace]
  exact ⟨EvalLexicalComposition.observe_iff.mpr (BlockMissing.missing strict p).1.thrown,rfl⟩

def prototype : Code Frame Unit :=
  .read fun s =>
    let world := s.env.realm.functions
    match world.role ctor with
    | .ctor => (isolate world.heap (AnnexIteration.read GeneratorMeta.poisonCall
        ctor (key "prototype") (.object ctor) 1)).bind fun pair =>
        match pair.1 with
        | .normal (.object i) => require (i = proto) (.done ())
        | _ => .blocked "constructor prototype is not an object"
    | _ => .blocked "expected the ReferenceError constructor"

theorem prototype_trace (inst : BlockMissing.Instance s.env v) : Trace prototype s () s := by
  rw [Trace,store_trace,prototype,store_read]
  dsimp only
  rw [inst.callable]
  dsimp only
  rw [store_bind,isolate_eq,trace_iff.mp (AnnexIteration.read_iff.mpr inst.prototype)]
  exact rfl

def inspect : Code Frame Unit :=
  (load "e2").bind fun actual => prototype.bind fun _ => .read fun s =>
    match actual with
    | .object i => fetch (s.env.realm.functions.heap.node i) fun obj =>
        require (obj.prototype = some proto) (.done ())
    | _ => .blocked "expected the thrown object"

theorem inspect_trace (visible : s.load "e2" = some v) (inst : BlockMissing.Instance s.env v) :
    Trace inspect s () s := by
  refine bind_iff.mpr ⟨v,s,?_,then_iff.mpr ⟨s,prototype_trace inst,?_⟩⟩
  · rw [Trace,trace_iff,load_eq,visible];rfl
  · obtain ⟨i,rfl,node,direct⟩ := inst.direct
    rw [Trace,store_trace,store_read]
    dsimp only
    rw [store_fetch,node];rfl

def recover (strict : Bool) (k : Tail) : Code Frame Unit :=
  (argument strict k).bind fun
  | .thrown e => .read fun outer => (catchEntry "e2" e).bind fun _ =>
      inspect.bind fun _ => modify (restore outer)
  | _ => .blocked "the first argument did not throw"

theorem recovered (strict p) (k : Tail) :
    let s := checked strict p
    let (v,t) := errorAt s
    Trace (recover strict k) s () (restore t (catcher t "e2" v)) := by
  dsimp only
  let result := errorAt (checked strict p)
  let entry := catcher result.2 "e2" result.1
  have seen : entry.load "e2" = some result.1 := (BlockBindings.handler_entry ..).1
  have inst : BlockMissing.Instance entry.env result.1 :=
    ⟨(BlockMissing.missing strict p).2.1.callable,(BlockMissing.missing strict p).2.1.prototype,
      (BlockMissing.missing strict p).2.1.direct⟩
  refine bind_iff.mpr ⟨_,_,skipped strict p k,?_⟩
  change Trace (.read fun outer => (catchEntry "e2" result.1).bind fun _ =>
    inspect.bind fun _ => modify (restore outer)) _ _ _
  rw [Trace,store_trace,store_read,store_prefix (BlockBindingsComposition.catchEntry_eq ..),
    store_prefix (store_trace.mp (inspect_trace seen inst))]
  rfl

end JsProof.Test262.BlockMissingComposition
