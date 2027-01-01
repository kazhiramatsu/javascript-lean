import JPreservationBridgeMutableFile

/-!
Run a counter loop as direct eval in an arbitrary strict caller. State
identity is used neither at entry nor at exit. A second invocation may
start from the first invocation's final state and reuse its caller.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Mutable
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar Assertion Observation World Completion Event returned)
open JsProof.Test262.Completions.Flow (Statement evaluate Listed driver)
open JsProof.Test262.Runtime (Lexeme)
open Cases
open Switch (Exact)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post : St} {cx : Ctx} {strict : Bool} {a : Assertion}

open Total.Heap
open Local (Parsed FreshEval strictRoot inEval singleArg callEval configure)
variable {base : St} {caller : Ctx} {n : Nat} {src : E .t_string} {file : Prog}
  {out : Out} {p : Counter}

def Counter.initialTable (p : Counter) (s : T) (n : Nat) := Local.freshTable s n [p.key]
def Counter.lastTable (p : Counter) (s : T) (n : Nat) :=
  Local.table (p.initialTable s n) p.key true (flag false)

structure Work (cfg : Input) (p : Counter) (root : FreshEval base caller n)
    (file : Prog) (st mid post : St) : Prop where
  raw : file.val = Series.top true p.raw
  source : Source .t_prog file.val
  annotated : (Global.prepare file).val = Series.top true p.code
  entered : Local.Installed cfg root (Global.prepare file).val [p.key] true st
  flips : ForLoop.Flip cfg st (inEval caller n) p.label p.enter mid post
  completed : Series.Plan cfg st (inEval caller n) p.code post.val
    (result "normal" (scalar p.old))
  after : post.val = Local.storeValue st.val (index n) (p.initialTable base.val n) p.key true
    (flag false)
  final : Local.Cell post.val (index n) (p.lastTable base.val n) p.key true (flag false)

theorem Counter.prepare (p : Counter) (root : FreshEval base caller n)
    (mode : caller.val.atN 3 = flag true)
    (bridge : Projects (Execution.Derives cfg)) :
    ∃ file st mid post, Work cfg p root file st mid post := by
  have original := p.original bridge
  let file := original.script true
  have bound : file.val = Series.top true p.raw := original.spelling true
  obtain ⟨st,entered⟩ := root.bind (cfg := cfg) (p.declared bridge bound)
    (by intro k member; have eq := List.mem_singleton.mp member; exact eq.symm ▸ p.named)
  have cell := entered.declared (k := p.key) (.head _)
  obtain ⟨mid,post,flips,written,finish⟩ :=
    ForLoop.flip_cell (key := p.label) bridge cell entered.context (root.inherits.2.trans mode)
      root.lexical p.enter
  exact ⟨file,st,mid,post,bound,bound.symm ▸ original.syntax true,p.annotated original bound,
    entered,flips,p.script bridge flips,written,finish⟩

variable {root : FreshEval base caller n}

theorem Work.frame (h : Work cfg p root file st mid post) :
    post.val.atN 0 = base.val.atN 0 ∧
    (∀ q, Bound (base.val.atN 1) q →
      getKey (post.val.atN 1) q = getKey (base.val.atN 1) q) ∧
    Allocation post.val (n+1) := by
  obtain ⟨_,a⟩ := h.entered.table.state.allocation
  have edit := h.entered.table.edited p.key (Local.mode true) (flag false)
  rw [h.after]
  refine ⟨edit.objects.trans h.entered.untouched.1,?_,?_⟩
  · intro q live
    have ne : q ≠ index n := fun eq => root.alloc.future_env (Nat.le_refl _) (eq ▸ live)
    exact (edit.other a ne).trans (h.entered.untouched.2 q live)
  · have alloc : Allocation st.val (n+1) := by
      rw [h.entered.image]
      exact (Local.initialized_image root.alloc [p.key]).1
    exact Local.allocation alloc h.entered.table.live _

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Mutable
