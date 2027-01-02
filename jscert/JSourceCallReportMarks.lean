import JSourceCallReportOperands

/-!
Each row carries a checked source range, a role in the diagnostic and
the path of the call it describes. The primary row is followed by loop
context, enclosing frames in source order, and the owning frame.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallReport
open CallTree (Tree Code)
open CallReader (Parsed)
open CallPosition CallDiagnostic
open CallOrder (atPath pathFor First)
open CallVisit (Probe Event Rule)
variable {source : String} {doc : Document} {q child : Code} {p : Pipe.Package}
  {path alt : List Nat} {args : List Code} {n i j : Nat}
  {x y : Flow.Val} {s : Flow.World} {a : Probe} {accepts : Rule} {cfg : Concrete.Input}
variable {f g : CallDiagnostic.Frame} {r : Issue} {chain : List Parent} {d : Detail}

structure Mark where
  path : List Nat
  label : String
  area : Span
  deriving Repr, DecidableEq

def extra (f : CallDiagnostic.Frame) : Reason → List Mark
  | .invoke => []
  | .test i _ b =>
    [⟨f.path,"For loop (command " ++ toString (i+1) ++ ")",b.whole⟩,
     ⟨f.path,"Loop update",b.update⟩]

def actualMark (f : CallDiagnostic.Frame) (pair : Span × Nat) : Mark :=
  ⟨f.path,"Argument " ++ toString (pair.2+1),pair.1⟩

def frameMarks (f : CallDiagnostic.Frame) : List Mark :=
  ⟨f.path,"Call expression",f.call⟩ ::
  ⟨f.path,"Function expression",f.function⟩ ::
  ⟨f.path,"Argument list",f.argumentList⟩ ::
  f.actuals.zipIdx.map (actualMark f)

def marksFor (r : Issue) : List Mark :=
  ⟨r.callee.path,r.label,r.primary⟩ ::
  (extra r.callee r.reason ++ (frames r.callers r.callee).flatMap frameMarks)

variable {m : Mark} {why : Reason}

theorem extra_valid (ready : Indexed source doc) (hit : Accurate source doc path p why)
    (mem : m ∈ extra f why) : m.area.Valid source := by
  cases why with
  | invoke => cases mem
  | test =>
    have ok := LoopSpan.valid hit ready
    rcases List.mem_cons.mp mem with rfl|tail
    · exact ok.1
    · cases List.mem_singleton.mp tail
      exact ok.2.2.1

theorem frame_valid (ready : Indexed source doc) (seen : Anchored source doc path p args f)
    (mem : m ∈ frameMarks f) : m.area.Valid source := by
  obtain ⟨call,fn,actuals,_⟩ := seen.valid ready
  rcases List.mem_cons.mp mem with rfl|mem
  · exact call
  rcases List.mem_cons.mp mem with rfl|mem
  · exact fn
  rcases List.mem_cons.mp mem with rfl|mem
  · exact actuals
  obtain ⟨⟨span,i⟩,hit,rfl⟩ := List.mem_map.mp mem
  obtain ⟨_,hi,eq⟩ := List.mem_zipIdx hit
  have position : f.actuals[i-0]? = some span := by
    rw [eq,List.getElem?_eq_getElem (by omega)]
  exact seen.actuals.valid ready seen.found position

theorem marks_valid (outcome : diagnose source accepts = .denied r)
    (mem : m ∈ marksFor r) : m.area.Valid source := by
  obtain ⟨doc,ready,d,_,whereAt⟩ := denied_iff.mp outcome
  rcases List.mem_cons.mp mem with rfl|context
  · exact whereAt.valid ready
  rcases List.mem_append.mp context with loop|calls
  · exact extra_valid ready whereAt.location loop
  obtain ⟨_,member,hit⟩ := List.mem_flatMap.mp calls
  obtain ⟨_,_,_,seen⟩ := frame_member whereAt member
  exact frame_valid ready seen hit

theorem argument_mark {u : Span} (hit : f.actuals[i]? = some u) :
    actualMark f (u,i) ∈ frameMarks f := by
  have pair : (f.actuals.zipIdx)[i]? = some (u,i) := by
    rw [List.getElem?_zipIdx,hit,Nat.zero_add]
    rfl
  exact .tail _ (.tail _ (.tail _ (List.mem_map_of_mem (List.mem_of_getElem? pair))))

theorem marks_complete (h : f ∈ frames r.callers r.callee) :
    ∀ m ∈ frameMarks f, m ∈ marksFor r := by
  intro row atFrame
  exact .tail _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,h,atFrame⟩))

end JsProof.JSCert.Source.CallReport

#print axioms JsProof.JSCert.Source.CallReport.extra_valid
#print axioms JsProof.JSCert.Source.CallReport.frame_valid
#print axioms JsProof.JSCert.Source.CallReport.marks_valid
#print axioms JsProof.JSCert.Source.CallReport.argument_mark
#print axioms JsProof.JSCert.Source.CallReport.marks_complete
