import FlowLexicalMemory
import Test262LexicalCaptureCell

/-!
Keep the early, stored and final memories distinct. The inner address
is chosen from the history length before extending the history. In the
shared-var case the inner closure instead captures the outer address.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LexicalCaptureComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ForOf.Lexical (Memory Local Atom Answer globals)
open LexicalCapture (Report before capture alter)
variable {h t u : Memory} {source : LexicalCapture.Input} {v : Atom} {r : Report}


def enter (p : LexicalCapture.Input) : Code Memory Unit :=
  modify fun h => if p.kind = .late then {h with outside := .tdz} else h.outerWrite p.outer

def storeInner (p : LexicalCapture.Input) : Code Memory Unit :=
  modify fun h => if p.kind = .shared then h.outerWrite p.inner else h.bind false p.inner

def finish (p : LexicalCapture.Input) : Code Memory Unit :=
  if p.kind = .late then modify fun h => h.outerWrite p.outer else .done ()

def run (p : LexicalCapture.Input) : Code Memory Report :=
  (enter p).bind fun _ => .read fun early =>
    let f := if p.kind = .late then none else some before
    let g := capture p.kind early
    (storeInner p).bind fun _ => .read fun stored =>
      (finish p).bind fun _ => .read fun final => .done ⟨early,stored,final,f,g⟩

theorem run_eq (p : LexicalCapture.Input) (h : Memory) :
    effect (run p) h = some (LexicalCapture.run p h,(LexicalCapture.run p h).final) := by
  obtain ⟨kind,x,y⟩ := p
  cases kind <;> rfl

theorem run_iff : Trace (run source) h r t ↔ LexicalCapture.run source h = r ∧ r.final = t := by
  rw [Trace,trace_iff,run_eq,Option.some.injEq,Prod.mk.injEq]
  exact and_congr_right fun eq => by cases eq; rfl

def first (r : Report) : Code Memory Answer :=
  match r.outer with
  | none => LexicalMemory.load globals
  | some f => LexicalMemory.invoke f

theorem first_iff {val : Answer} :
    Trace (first r) r.final val t ↔ LexicalCapture.readFirst r = some val ∧ r.final = t := by
  unfold first LexicalCapture.readFirst
  cases r.outer
  · exact LexicalMemory.load_iff
  · exact LexicalMemory.invoke_iff

theorem captured (hit : Trace (run source) h r t) :
    Trace (LexicalMemory.invoke r.inner) r.stored (.normal source.inner) r.stored ∧
    Trace (LexicalMemory.invoke r.inner) t (.normal source.inner) t ∧
    Trace (first r) t (.normal source.result) t := by
  obtain ⟨rfl,rfl⟩ := run_iff.mp hit
  exact ⟨LexicalMemory.invoke_iff.mpr ⟨LexicalCapture.at_capture ..,rfl⟩,
    LexicalMemory.invoke_iff.mpr ⟨LexicalCapture.after_scope ..,rfl⟩,
    first_iff.mpr ⟨(LexicalCapture.timing ..).2.2.2,rfl⟩⟩

def alterLater (later : List Local) (v : Atom) : Code Memory Unit :=
  (modify fun (h : Memory) => h.outerWrite v).bind fun _ =>
    modify fun h => {h with locals := h.locals ++ later}

theorem later (hit : Trace (run source) h r t) (more : List Local) (v : Atom) :
    let post := alter t more v
    Trace (alterLater more v) t () post ∧
    Trace (LexicalMemory.invoke before) post (.normal v) post ∧
    Trace (LexicalMemory.invoke r.inner) post
      (.normal (if source.kind = .shared then v else source.inner)) post := by
  obtain ⟨rfl,rfl⟩ := run_iff.mp hit
  have eq := LexicalCapture.changed source h more v
  exact ⟨trace_iff.mpr rfl,LexicalMemory.invoke_iff.mpr ⟨eq.1,rfl⟩,
    LexicalMemory.invoke_iff.mpr ⟨eq.2,rfl⟩⟩

end JsProof.Test262.LexicalCaptureComposition
