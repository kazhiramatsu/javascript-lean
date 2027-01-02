import FlowBlockBindingsRun
import Test262BlockMissing

/-!
The first catch can resolve its own parameter, but cannot resolve
the local that went out of scope during the throw. The local cell is
still present in memory. Both writes to the global flag use the actual
data property operations.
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

def global : Projection Objects.Object Frame :=
  projection (fun s => s.env.realm.globals)
    (fun s g => {s with env := {s.env with realm := {s.env.realm with globals := g}}})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def setup : Code Frame Unit :=
  global.lift id ((AnnexEvalComposition.declare (key "caught") false).bind fun _ =>
    AnnexEvalComposition.overwrite "caught" (flag false))

theorem setup_trace (strict : Bool) : Trace setup (initial strict) () (enter strict) := by
  rw [Trace,store_trace,setup,lift_store,store_then,AnnexEvalComposition.declare_eq]
  change Option.map (global.put (initial strict)) (LexicalDynamic.declare {} (key "caught") false
    >>= store (AnnexEvalComposition.overwrite "caught" (flag false))) = _
  have opened : (LexicalDynamic.declare {} (key "caught") false >>=
      store (AnnexEvalComposition.overwrite "caught" (flag false))) = BlockMissing.declare := by
    apply continue_eq
    intro g; exact AnnexEvalComposition.overwrite_eq ..
  rw [opened,BlockMissing.flag_updates.1];rfl

def start (p : BlockMissing.Program) : Code Frame Unit :=
  setup.bind fun _ => (run (protectedBlock p)).bind fun
    | .thrown value => (catchEntry "e" value).bind fun _ =>
        global.lift id (AnnexEvalComposition.overwrite "caught" (flag true))
    | _ => .blocked "expected a throw into the outer handler"

theorem start_trace (strict p) : Trace (start p) (initial strict) () (probe strict p) := by
  refine then_iff.mpr ⟨_,setup_trace strict,bind_iff.mpr
    ⟨_,_,run_iff.mpr (BlockMissing.block_exit strict p).1,?_⟩⟩
  change Trace ((catchEntry "e" (num p.raised)).bind fun _ =>
    global.lift id (AnnexEvalComposition.overwrite "caught" (flag true))) _ _ _
  rw [Trace,store_trace,store_prefix (BlockBindingsComposition.catchEntry_eq ..),
    lift_store,AnnexEvalComposition.overwrite_eq]
  rfl

theorem discarded (strict p) :
    Trace (start p) (initial strict) () (probe strict p) ∧
    (probe strict p).site "xx" = none ∧
    LexicalInit.lookup 0 (escaped strict p).env.memory =
      some ⟨false,.initialized (num p.bound)⟩ :=
  ⟨start_trace strict p,(BlockMissing.first_catch strict p).2.2,
    (BlockMissing.block_exit strict p).2.2⟩

def first (p : BlockMissing.Program) : Code Frame Unit :=
  (start p).bind fun _ => checkValue "e" (num p.expected)

theorem first_iff : Trace (first p) (initial strict) () t ↔
    num p.raised = num p.expected ∧ t = checked strict p := by
  have test (same : num p.raised = num p.expected) :
      Trace (checkValue "e" (num p.expected)) (probe strict p) () (checked strict p) :=
    store_trace.mpr ((checkValue_eq ..).trans (BlockMissing.first_check same))
  rw [first,then_iff]
  constructor
  · rintro ⟨s,hit,ok⟩
    obtain rfl := (unique hit (start_trace strict p)).2
    obtain ⟨_,_,read,_⟩ := BlockBindingsComposition.compares ok
    have lhs : Trace (load "e") (probe strict p) (num p.raised) (probe strict p) := by
      rw [Trace,trace_iff,load_eq,(BlockMissing.first_catch strict p).1];rfl
    have same := (unique lhs read).1
    exact ⟨same,(unique ok (test same)).2⟩
  · rintro ⟨same,rfl⟩; exact ⟨_,start_trace ..,test same⟩

end JsProof.Test262.BlockMissingComposition
