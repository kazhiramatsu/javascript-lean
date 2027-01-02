import FlowAnnexParameterSample
import Test262AnnexCaptureOpen

/-!
The outer environment and the captured binding have the same value
after publication. Return the local function from allocation, then
read the exported value separately. Later assignment can affect just
one of these two cells.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexCaptureComposition
open Objects Flow.Linear
open AnnexEval (State Home V Form Literal Block)
open AnnexCapture (Frame)
open GeneratorMeta (num key str ascii)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {s t u : State} {v r q : V} {strict : Bool} {x y z : Frame} {n i : Nat}
  {p : AnnexCapture.Program} {h : Home} {b : Block}


open AnnexBarrierComposition (localFunction local_eq)
open AnnexEvalComposition (get get_eq write write_iff choose choose_eq)

def seed (h : Home) : Code State Unit :=
  (isolate ({} : Object) (AnnexParameterComposition.slots (AnnexCapture.slots h))).bind fun out =>
    .write {globals := out.2} (.done ())

theorem seed_eq (h : Home) : store (seed h) {} = AnnexCapture.seed h := by
  rw [seed,store_bind,isolate_eq,store_effect,AnnexParameterComposition.slots_eq,AnnexCapture.seed]
  cases AnnexParameter.declare (AnnexCapture.slots h) {} <;> rfl

def publish (h : Home) (b : Block) : Code State V :=
  (choose b.form.control).bind fun
  | .f => (localFunction .undef b.result).bind fun f =>
    (write h .f f).bind fun _ => .done f
  | .alternate => .blocked "wrong declaration"

theorem publish_iff :
    Trace (publish h b) t v u ↔ AnnexBarrier.Entered h [] b t u ∧
      v = (AnnexEval.enter t b.result).localF := by
  have selected : effect (choose b.form.control) t = some (.f,t) := by
    rw [choose_eq,← AnnexEval.Form.selected,AnnexEval.selects];rfl
  rw [Trace,trace_iff,publish,sequence,selected]
  dsimp only [Bind.bind,Option.bind]
  rw [sequence,local_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [← trace_iff,← AnnexBarrier.enter_iff,AnnexBarrier.enterBlock,
    ite_eq_left (by rfl),AnnexEval.executeBlock,AnnexEval.selects]
  change Trace _ _ v u ↔ _
  rw [then_iff]
  constructor
  · rintro ⟨_,ok,last⟩
    obtain ⟨rfl,rfl⟩ := done_iff.mp last
    exact ⟨write_iff.mp ok,rfl⟩
  · rintro ⟨ok,rfl⟩
    exact ⟨_,write_iff.mpr ok,done_iff.mpr ⟨rfl,rfl⟩⟩

def exportTo (h : Home) (v : V) : Code State Nat :=
  match v with
  | .object i =>
    match h with
    | .global => .done i
    | .caller => (AnnexParameterComposition.capture "varBinding" v).bind fun _ => .done i
  | _ => .blocked "missing function reference"

def exportFresh (h : Home) : Code State Nat := (get h .f).bind (exportTo h)

theorem export_iff : Trace (exportFresh h) u i s ↔ AnnexEval.get u h .f = some (.object i) ∧
    (match h with
    | .global => s = u
    | .caller => AnnexParameter.Stored "varBinding" (.object i) u s) := by
  rw [Trace,trace_iff,exportFresh,sequence,get_eq]
  cases h with
  | global =>
    cases AnnexEval.get u .global .f with
    | none => exact ⟨fun h => (nomatch h),fun h => (nomatch h.1)⟩
    | some x =>
      cases x with
      | object j =>
        exact ⟨fun h => by cases h;exact ⟨rfl,rfl⟩,fun ⟨a,b⟩ => by cases a;cases b;rfl⟩
      | _ => exact ⟨fun h => (nomatch h),fun h => (nomatch h.1)⟩
  | caller =>
    cases AnnexEval.get u .caller .f with
    | none => exact ⟨fun h => (nomatch h),fun h => (nomatch h.1)⟩
    | some x =>
      cases x with
      | object j =>
        dsimp only [Option.map,Bind.bind,Option.bind,exportTo]
        rw [sequence,store_effect,AnnexParameterComposition.capture_eq,← AnnexParameter.stored_iff]
        cases ev : AnnexParameter.store "varBinding" (.object j) u with
        | none =>
          refine ⟨fun h => (nomatch h),?_⟩
          rintro ⟨a,b⟩
          cases a
          rw [ev] at b
          cases b
        | some a =>
          constructor
          · intro h
            cases h
            exact ⟨rfl,ev⟩
          · rintro ⟨e,b⟩
            cases e
            rw [ev] at b
            cases b
            rfl
      | _ => exact ⟨fun h => (nomatch h),fun h => (nomatch h.1)⟩

end JsProof.Test262.AnnexCaptureComposition
