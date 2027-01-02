import JSourceCallReportUnderline

/-!
English formatting for the verified source positions. Printed line and
column numbers, argument numbers, command numbers and request numbers
start at one. Byte intervals are zero-based with exclusive ends.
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

def pointText (pt : Point) : String := s!"{pt.line}:{pt.column}"

def interval (row : Row) : String :=
  let area := row.mark.area
  s!"{pointText row.first}–{pointText row.limit}  bytes [{area.start},{area.stop})"

def route (path : List Nat) : String :=
  "root" ++ String.join (path.map fun i => s!" > argument {i+1}")

def line (row : Row) : String :=
  s!"  {route row.mark.path}   {row.mark.label}   {interval row}"

def snippetText (source : String) (row : Row) : String :=
  let p := preview source row.mark.area
  let number := toString row.first.line
  let pad := String.ofList (List.replicate number.length ' ')
  s!"{number} | {p.text}\n{pad} | {p.wave}"

def heading (r : Issue) (row : Row) : String :=
  s!"{row.mark.label} at {interval row}\n" ++
  s!"Request {r.requestIndex+1} in execution order, call {r.callId} in source order\n" ++
  s!"Argument path   {route row.mark.path}"

def resultText : Flow.Val → String
  | .object 21 => "globalThis"
  | .primitive .undef => "undefined"
  | .primitive (.flag b) => toString b
  | v => reprStr v

def approvedText (y : Flow.Val) : String :=
  s!"All requests permitted. The expression returns {resultText y}."

def unsupportedText :=
  "Source or byte positions could not be verified. No location is available."

def deniedText (source : String) (r : Issue) : String :=
  let head := describe source ⟨r.callee.path,r.label,r.primary⟩
  let details := (rows source r).tail.map line
  String.intercalate "\n" ([heading r head,snippetText source head,
    "Locations (line:byte-column, exclusive ends)"] ++ details)

structure Output where
  code : Nat
  message : String
  positions : List Row
  deriving Repr, DecidableEq

def report (source : String) (accepts : Rule) : Output :=
  match diagnose source accepts with
  | .unsupported => ⟨2,unsupportedText,[]⟩
  | .approved y => ⟨0,approvedText y,[]⟩
  | .denied r => ⟨1,deniedText source r,rows source r⟩

def render (source : String) (accepts : Rule) := (report source accepts).message

theorem header_and_details (outcome : diagnose source accepts = .denied r) :
    ∃ row tail,
      (report source accepts).positions = row :: tail ∧
      row.mark = ⟨r.callee.path,r.label,r.primary⟩ ∧
      render source accepts = String.intercalate "\n" ([heading r row,snippetText source row,
        "Locations (line:byte-column, exclusive ends)"] ++ tail.map line) := by
  obtain ⟨tail,eq⟩ := List.head?_eq_some_iff.mp (rows_head source r)
  refine ⟨describe source ⟨r.callee.path,r.label,r.primary⟩,tail,?_,rfl,?_⟩
  · rw [report,outcome]; exact eq
  · rw [render,report,outcome]
    dsimp only [deniedText]
    rw [eq]; rfl

theorem output_exact {row : Row} (hit : row ∈ (report source accepts).positions) :
    Exact source row := by
  unfold report at hit
  cases result : diagnose source accepts <;> rw [result] at hit
  · cases hit
  · cases hit
  · exact rows_exact result hit

theorem output_unique (source : String) (accepts : Rule) :
    ((report source accepts).positions.map fun row => row.mark.area).Nodup := by
  unfold report
  cases diagnose source accepts with
  | unsupported | approved => exact .nil
  | denied r => exact rows_distinct source r

theorem output_none :
    (report source accepts).positions = [] ↔ ¬ ∃ r, diagnose source accepts = .denied r := by
  unfold report
  cases diagnose source accepts with
  | unsupported | approved => simp
  | denied r =>
    obtain ⟨_,eq⟩ := List.head?_eq_some_iff.mp (rows_head source r)
    simp [eq]

end JsProof.JSCert.Source.CallReport

#print axioms JsProof.JSCert.Source.CallReport.header_and_details
#print axioms JsProof.JSCert.Source.CallReport.output_exact
#print axioms JsProof.JSCert.Source.CallReport.output_unique
#print axioms JsProof.JSCert.Source.CallReport.output_none
