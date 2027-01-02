import JSourceCallReportLocations

/-!
One-based lines and byte columns, computed from the original UTF-8
stream. CRLF counts once. A lone CR or LF counts once as well. Every
reported interval has an exact nonempty slice in that stream.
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

def inlineByte (c : Char) : Bool := c != '\r' && c != '\n'

def lineBreaks : List Char → Nat
  | [] => 0
  | '\r' :: '\n' :: rest => lineBreaks rest + 1
  | c :: rest => lineBreaks rest + if inlineByte c then 0 else 1

structure Point where
  line : Nat
  column : Nat
  deriving Repr, DecidableEq

def leftPart (before : List Char) := (before.reverse.takeWhile inlineByte).reverse

def fromBytes (before : List Char) : Point :=
  ⟨lineBreaks before + 1,(leftPart before).length + 1⟩

def cursor (source : String) (i : Nat) := fromBytes ((bytes source).take i)

def slice (source : String) (area : Span) :=
  ((bytes source).drop area.start).take (area.stop-area.start)

structure Row where
  mark : Mark
  first : Point
  limit : Point
  deriving Repr, DecidableEq

def describe (source : String) (m : Mark) : Row :=
  ⟨m,cursor source m.area.start,cursor source m.area.stop⟩

def rows (source : String) (r : Issue) := (locations r).map (describe source)

structure Exact (source : String) (row : Row) : Prop where
  valid : row.mark.area.Valid source
  split : ∃ before after, let piece := slice source row.mark.area
    bytes source = before ++ piece ++ after ∧
    before.length = row.mark.area.start ∧
    before.length + piece.length = row.mark.area.stop ∧
    piece ≠ [] ∧ row.first = fromBytes before ∧ row.limit = fromBytes (before ++ piece)

variable {m : Mark} {row : Row}

theorem byte_count (source : String) :
    (bytes source).length = source.utf8ByteSize := by
  rw [bytes,List.length_map,Array.length_toList,ByteArray.size_data,String.size_toByteArray]

theorem describe_exact (h : m.area.Valid source) : Exact source (describe source m) := by
  let before := (bytes source).take m.area.start
  let after := (bytes source).drop m.area.stop
  have bound := byte_count source
  have beginAt : before.length = m.area.start := by
    unfold before
    rw [List.length_take]
    unfold Span.Valid at h
    omega
  have size : (slice source m.area).length = m.area.stop - m.area.start := by
    rw [slice,List.length_take,List.length_drop]
    unfold Span.Valid at h
    omega
  have whole : before ++ slice source m.area = (bytes source).take m.area.stop := by
    have lengthEq := Nat.add_sub_of_le (Nat.le_of_lt h.1)
    exact List.take_add.symm.trans (congrArg (fun i => (bytes source).take i) lengthEq)
  refine ⟨h,before,after,?_,beginAt,?_,?_,rfl,?_⟩
  · dsimp only [describe]
    rw [whole]
    exact (List.take_append_drop _ _).symm
  · dsimp only [describe]
    rw [beginAt,size,Nat.add_sub_of_le (Nat.le_of_lt h.1)]
  · intro empty
    change slice source m.area = [] at empty
    rw [empty,List.length_nil] at size
    unfold Span.Valid at h
    omega
  · change _ = fromBytes (before ++ slice source m.area)
    rw [whole]; rfl

theorem rows_exact (outcome : diagnose source accepts = .denied r)
    (hit : row ∈ rows source r) : Exact source row := by
  obtain ⟨_,mem,rfl⟩ := List.mem_map.mp hit
  exact describe_exact (locations_valid outcome mem)

theorem rows_distinct (source : String) (r : Issue) :
    ((rows source r).map fun row => row.mark.area).Nodup := by
  rw [rows,List.map_map]
  exact locations_unique r

theorem rows_head (source : String) (r : Issue) :
    (rows source r).head? = some (describe source ⟨r.callee.path,r.label,r.primary⟩) := by
  rw [rows,List.head?_map,primary]
  rfl

theorem crlf (rest : List Char) :
    lineBreaks ('\r' :: '\n' :: rest) = lineBreaks rest + 1 := rfl

end JsProof.JSCert.Source.CallReport

#print axioms JsProof.JSCert.Source.CallReport.byte_count
#print axioms JsProof.JSCert.Source.CallReport.describe_exact
#print axioms JsProof.JSCert.Source.CallReport.rows_exact
#print axioms JsProof.JSCert.Source.CallReport.rows_distinct
#print axioms JsProof.JSCert.Source.CallReport.rows_head
#print axioms JsProof.JSCert.Source.CallReport.crlf
