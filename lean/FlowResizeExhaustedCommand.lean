import FlowResizeExhaustedInvoke
import FlowTypedStorageGetter
import FlowTypedResizeBlock

/-! Resize updates only the block and next updates only the cursor
and its heap. A getter reads the block held at its own invocation. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeExhausted
open TypedRABExhausted (iteratorId Command Pair)
open IteratorResize (layout)
open IteratorIndexed (Level base)
open Objects.Iteration
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
variable {p : TypedRABExhausted.Program} {le done : Bool} {b t : Block}
  {w z : Level} {i j n : Nat} {v : Values.Datum} {q : Pair} {xs ys : List Command}
open TypedStorage (Returned returned_iff)
open TypedArrayBrands (number)
open TypedArrayInstances (Getter)
open TypedArrayFamily (projection)
open TypedResizeComposition (adjust adjust_iff)

abbrev Frame := Block × Level

def Measured (p : TypedRABExhausted.Program) (b : Block) (q : Pair) :=
  Returned (p.shape.layout .int8) (.live b.size) .length (number q.count) ∧
  Returned (p.shape.layout .int8) (.live b.size) .byteOffset (number q.offset)

theorem measured_iff : Measured p b q ↔ TypedRABExhausted.Checked p b q :=
  and_congr returned_iff returned_iff

def check (p : TypedRABExhausted.Program) (g : Getter) (n : Nat) : Code Frame Unit :=
  .read fun a =>
    let l := p.shape.layout .int8
    let h := projection l.kind .prototype g.key
    let op := TypedStorage.getter l (.live a.1.size) g (fun _ _ _ mem => (.typeError,mem))
    (isolate h op).bind fun out => require (out.1 = .normal (number n)) (.done ())

theorem check_run {g : Getter}
    (ok : Returned (p.shape.layout .int8) (.live b.size) g (number n)) :
    Runs machine (check p g n) (b,w) () (b,w) := by
  refine Runs.read_iff.mpr (Runs.bind_iff.mpr ⟨(.normal (number n),projection .int8 .prototype g.key),
    (b,w),?_,?_⟩)
  · exact Flow.Linear.isolate_iff.mpr
      ⟨Flow.VM.execution_iff.mp (ok (fun _ _ _ mem => (.typeError,mem))),rfl⟩
  · exact require_iff.mpr ⟨rfl,Runs.done_iff.mpr ⟨rfl,rfl⟩⟩

def buffers : Flow.Linear.Cell Frame Block :=
  ⟨Prod.fst,fun a b => (b,a.2),fun _ _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩

def cursors : Flow.Linear.Cell Frame Level :=
  ⟨Prod.snd,fun a w => (a.1,w),fun _ _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩

def run (p : TypedRABExhausted.Program) (le : Bool) : Command → Code Frame Unit
  | .resize n =>
    (buffers.embed (adjust 0 n true)).bind fun ok => require (ok = true) (.done ())
  | .check q => (check p .length q.count).bind fun _ => check p .byteOffset q.offset
  | .next done v => .read fun a => cursors.embed (next p le a.1 done v)

theorem resized (ok : Trace (adjust 0 n true) b true t) :
    Runs machine (run p le (.resize n)) (b,w) () (t,w) :=
  Runs.bind_iff.mpr ⟨true,(t,w),buffers.frame.mpr ⟨t,Flow.VM.execution_iff.mp ok,rfl⟩,
    require_iff.mpr ⟨rfl,Runs.done_iff.mpr ⟨rfl,rfl⟩⟩⟩

theorem measured (ok : Measured p b q) :
    Runs machine (run p le (.check q)) (b,w) () (b,w) :=
  Runs.bind_iff.mpr ⟨(),(b,w),check_run ok.1,check_run ok.2⟩

theorem requested (ok : Reply p le b w done v i z) :
    Runs machine (run p le (.next done v)) (b,w) () (b,z) :=
  Runs.read_iff.mpr (cursors.frame.mpr ⟨z,next_run ok,rfl⟩)

end JsProof.Test262.ResizeExhausted
