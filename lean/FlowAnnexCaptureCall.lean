import FlowAnnexCaptureOpen
import Test262AnnexCaptureRun

/-!
Each invocation keeps the saved function identity, publishes the old
binding, assigns a new local value, publishes the new binding and
returns through the function table. The state projection writes back
to the same frame. The call-boundary split follows JsPrettyRules.v
2607–2619 and the saved scope lookup in JsInterpreter.v 1340–1354.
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


open AnnexParameterComposition (capture capture_eq)
open AnnexEvalComposition (invoke invoke_eq get get_eq readGlobal readGlobal_eq)
open AnnexCapture (exportRef)
def outer : Projection State Frame :=
  projection Frame.state (fun x s => {x with state := s})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def sample (name : String) : Code Frame Unit :=
  .read fun x => outer.lift id (capture name x.cell)

theorem sample_eq (name : String) (x : Frame) :
    store (sample name) x =
    (AnnexParameter.store name x.cell x.state).map fun s => {x with state := s} := by
  rw [sample,store_read,AnnexEvalComposition.lift_store,capture_eq]
  rfl

def assign (n : Nat) : Code Frame Unit :=
  .read fun x => .write {x with cell := num n} (.done ())

def call (n : Nat) (q : V) : Code Frame V :=
  .read fun x => Flow.Linear.require (Properties.same q (.object x.ref) = true) (
    (sample "initialBV").bind fun _ =>
      (assign n).bind fun _ =>
        (sample "currentBV").bind fun _ => outer.lift id (invoke q))

theorem call_eq (n : Nat) (q : V) (x : Frame) :
    effect (call n q) x = AnnexCapture.call n q x := by
  rw [call,effect,require_eq,AnnexCapture.call]
  apply continue_eq
  intro _
  rw [sequence,store_effect,sample_eq]
  cases AnnexParameter.store "initialBV" x.cell x.state with
  | none => rfl
  | some s =>
    dsimp only [Bind.bind,Option.bind,Option.map,assign,effect]
    rw [sequence]
    dsimp only [Bind.bind,Option.bind,effect]
    rw [sequence,store_effect,sample_eq]
    dsimp only
    cases AnnexParameter.store "currentBV" (num n) s with
    | none => rfl
    | some t =>
      dsimp only [Bind.bind,Option.bind,Option.map]
      rw [lift_eq,invoke_eq]
      dsimp only [outer,projection]
      cases AnnexEval.invoke t q <;> rfl

theorem call_iff : Trace (call n q) x r y ↔ AnnexCapture.Called n q x r y := by
  rw [Trace,trace_iff,call_eq,AnnexCapture.call_iff]

def Reads (op : Code Frame V) (read : State → Option V) :=
  ∀ x v y, Trace op x v y ↔ read x.state = some v ∧ y = x

theorem reads {op : Code State V} {read : State → Option V}
    (law : ∀ s, effect op s = (read s).map fun v => (v,s)) :
    Reads (outer.lift id op) read := by
  intro x v y
  rw [Trace,trace_iff,lift_eq,law]
  dsimp only [outer,projection]
  cases read x.state with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h.1⟩
  | some v =>
    exact ⟨fun h => by cases h;exact ⟨rfl,rfl⟩,fun ⟨e,f⟩ => by cases e;cases f;rfl⟩

def receiver (h : Home) := outer.lift id (get h .f)
def saved (name : String) := outer.lift id (readGlobal name)
def exported : Home → Code Frame V
  | .global => receiver .global
  | .caller => saved "varBinding"

theorem receiver_reads (h : Home) : Reads (receiver h) (fun s => AnnexEval.get s h .f) :=
  reads (get_eq h .f)

theorem saved_reads (name : String) : Reads (saved name) (fun s => AnnexEval.own s.globals name) :=
  reads (readGlobal_eq name)

theorem exported_reads (h : Home) : Reads (exported h) (exportRef h) := by
  cases h
  · exact saved_reads _
  · exact receiver_reads _

end JsProof.Test262.AnnexCaptureComposition
