import JSourceCallReportLines

/-!
A multi-line span displays its first line, retaining the entire range
in the accompanying metadata. Expanding tabs to four spaces in both the
snippet and the underline keeps the two aligned on these ASCII inputs.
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

structure Preview where
  left : List Char
  selected : List Char
  right : List Char
  deriving Repr, DecidableEq

def preview (source : String) (area : Span) : Preview :=
  let suffix := ((bytes source).drop area.start).takeWhile inlineByte
  let width := area.stop - area.start
  ⟨leftPart ((bytes source).take area.start),suffix.take width,suffix.drop width⟩

def expandTabs (chars : List Char) : List Char :=
  chars.flatMap fun c => if c = '\t' then [' ',' ',' ',' '] else [c]

def Preview.raw (p : Preview) := p.left ++ p.selected ++ p.right

def Preview.text (p : Preview) : String := String.ofList (expandTabs p.raw)

def Preview.wave (p : Preview) : String :=
  String.ofList (List.replicate (expandTabs p.left).length ' ' ++
    List.replicate (expandTabs p.selected).length '~')

theorem selected_exact (source : String) (area : Span) :
    (preview source area).selected = (slice source area).takeWhile inlineByte :=
  List.take_takeWhile

theorem at_column (source : String) (m : Mark) :
    (describe source m).first.column = (preview source m.area).left.length + 1 := rfl

theorem snippet (source : String) {area : Span} (ok : area.Valid source) :
    let p := preview source area
    ∃ before after, bytes source = before ++ p.raw ++ after ∧
      before.length + p.left.length = area.start ∧
      area.start + p.selected.length ≤ area.stop := by
  let prior := (bytes source).take area.start
  let rest := (bytes source).drop area.start
  let before := (prior.reverse.dropWhile inlineByte).reverse
  let after := rest.dropWhile inlineByte
  have left : before ++ leftPart prior = prior := by
    unfold leftPart before
    rw [← List.reverse_append,List.takeWhile_append_dropWhile,List.reverse_reverse]
  have right : rest.takeWhile inlineByte ++ after = rest := List.takeWhile_append_dropWhile
  have size := byte_count source
  have shape := congrArg List.length left
  unfold prior at shape
  rw [List.length_append,List.length_take] at shape
  refine ⟨before,after,?_,?_,?_⟩
  · dsimp only [Preview.raw,preview]
    rw [List.append_assoc (leftPart _),List.take_append_drop,← List.append_assoc before,left,
      List.append_assoc,right]
    exact (List.take_append_drop area.start (bytes source)).symm
  · change before.length + (leftPart ((bytes source).take area.start)).length = area.start
    unfold Span.Valid at ok
    omega
  · dsimp only [preview]
    rw [List.length_take]
    unfold Span.Valid at ok
    omega

theorem expansion_size (chars : List Char) : chars.length ≤ (expandTabs chars).length := by
  induction chars with
  | nil => exact Nat.le_refl 0
  | cons c cs ih =>
    rw [expandTabs,List.flatMap_cons,List.length_append,List.length_cons]
    unfold expandTabs at ih
    split <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem wave_bounds (p : Preview) :
    p.wave.toList.length = (expandTabs p.left).length + (expandTabs p.selected).length ∧
    (expandTabs p.left).length + (expandTabs p.selected).length ≤ p.text.toList.length := by
  simp only [Preview.wave,Preview.text,Preview.raw,String.toList_ofList,
    List.length_append,List.length_replicate,expandTabs,List.flatMap_append]
  exact ⟨trivial,Nat.le_add_right _ _⟩

end JsProof.JSCert.Source.CallReport

#print axioms JsProof.JSCert.Source.CallReport.selected_exact
#print axioms JsProof.JSCert.Source.CallReport.at_column
#print axioms JsProof.JSCert.Source.CallReport.snippet
#print axioms JsProof.JSCert.Source.CallReport.expansion_size
#print axioms JsProof.JSCert.Source.CallReport.wave_bounds
