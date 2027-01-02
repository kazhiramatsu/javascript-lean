import FlowResizeStablePost

/-! The outer program starts a fresh callback frame. Its body runs
in each invocation on the current heap. The log and final heap used
to discharge the assertions must come from that same execution. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeStable
open IteratorStable (Handler Query Expected Context converted increment collected resultId)
open IteratorResizeCallback (State Memory initial callbackId concrete)
open IteratorRegrow (Views)
open IteratorResize (Buffer Image Region)
open Flow.Linear (Code machine effect fetch require require_iff insist test isolate)
open Flow (Runs)
open Objects.ArrayCallback (Method Trail)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.Iteration
open Values (Datum)
open GeneratorMeta (V)
open TypedArrayResize (format)
open DataViewFlow (Trace)
variable {q : Query} {m : Method} {fn : Handler} {c : Context} {vs : Views}
  {s : Buffer} {e : Element} {le big : Bool} {b : Block}
  {i n : Nat} {v : V} {h t : Memory} {out : Trail IteratorResizeCallback.State}
open Flow.Callback
abbrev Call := Entry.Code IteratorResizeCallback.State Query (Objects.Completion V)

def execute (x : Call) :=
  Flow.Linear.Port.resolve Entry.heap (Entry.respond closure) x

def Issued (x : Call) (out : Trail IteratorResizeCallback.State) :=
  Trace (execute x) ⟨initial,[]⟩ out.result ⟨out.heap,out.events.reverse⟩

def Observed (q : Query) (out : Trail IteratorResizeCallback.State) :=
  ∃ v, out.result = .normal v ∧ Trace (verify q.method v q.expected) out.heap () out.heap

def Compared (x : Call) (q : Query) (out : Trail IteratorResizeCallback.State) :=
  Issued x out ∧ Observed q out

def compare (x : Call) (q : Query) : Code Unit Unit :=
  (isolate ⟨initial,[]⟩ (execute x)).bind fun
    | (.normal v,t) =>
      (isolate t.heap (verify q.method v q.expected)).bind fun _ => .done ()
    | _ => .blocked "unexpected callback failure"

variable {x : Call}

theorem issued_iff : Issued x out ↔
    Runs (Entry.machine closure) x ⟨initial,[]⟩ out.result ⟨out.heap,out.events.reverse⟩ := by
  rw [Issued,Trace,Flow.VM.execution_iff]
  exact Flow.Linear.Port.resolve_iff

theorem observed_iff : Observed q out ↔
    ∃ v, out.result = .normal v ∧ q.expected.Verified q.method out.heap v := by
  constructor
  · rintro ⟨v,eq,ran⟩
    exact ⟨v,eq,(verify_iff.mp (Flow.VM.execution_iff.mp ran)).1⟩
  · rintro ⟨v,eq,ok⟩
    exact ⟨v,eq,Flow.VM.execution_iff.mpr (verify_iff.mpr ⟨ok,rfl⟩)⟩

theorem compare_iff : Trace (compare x q) () () () ↔ ∃ o, Compared x q o := by
  rw [Trace,Flow.VM.execution_iff,compare,Runs.bind_iff]
  constructor
  · rintro ⟨⟨status,t⟩,⟨⟩,run,post⟩
    obtain ⟨seen,_⟩ := Flow.Linear.isolate_iff.mp run
    cases status with
    | typeError | throwValue => cases post
    | normal y =>
      obtain ⟨⟨⟨⟩,u⟩,_,checked,_⟩ := Runs.bind_iff.mp post
      have ok := (Flow.Linear.isolate_iff.mp checked).1
      obtain ⟨_,eq⟩ := verify_iff.mp ok
      cases eq
      refine ⟨⟨.normal y,t.heap,t.log.reverse⟩,?_,y,rfl,Flow.VM.execution_iff.mpr ok⟩
      rw [Issued,Trace,Flow.VM.execution_iff]
      dsimp only
      rw [List.reverse_reverse]
      exact seen
  · rintro ⟨o,call,y,eq,post⟩
    have run := Flow.VM.execution_iff.mp call
    rw [eq] at run
    refine ⟨(.normal y,⟨o.heap,o.events.reverse⟩),(),Flow.Linear.isolate_iff.mpr ⟨run,rfl⟩,?_⟩
    exact Runs.bind_iff.mpr ⟨((),o.heap),(),Flow.Linear.isolate_iff.mpr
      ⟨Flow.VM.execution_iff.mp post,rfl⟩,.done⟩

end JsProof.Test262.ResizeStable
