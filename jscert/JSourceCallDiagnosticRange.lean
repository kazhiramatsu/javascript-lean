import JSourceCallOrderExamples
import JSourceCallPositionUpdate

/-!
All ranges use zero-based UTF-8 byte offsets, with exclusive ends.
The function expression ends at its closing brace. In particular, the
grouping parenthesis and whitespace before the arguments are excluded.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallDiagnostic
open CallTree (Tree Code)
open CallReader (Parsed)
open CallPosition
open CallOrder (atPath pathFor First)
open CallVisit (Probe Event Rule)
variable {source : String} {doc : Document} {q child : Code} {p : Pipe.Package}
  {path alt : List Nat} {args : List Code} {n i j : Nat}
  {x y : Flow.Val} {s : Flow.World} {a : Probe} {accepts : Rule} {cfg : Concrete.Input}

open CallReader (body head operation)

structure Span where
  start : Nat
  stop : Nat
  deriving Repr, DecidableEq

def Span.Valid (r : Span) (source : String) :=
  r.start < r.stop ∧ r.stop ≤ source.utf8ByteSize

def expression (site : Site) : Span := ⟨site.opening,site.stop⟩
def arguments (site : Site) : Span := ⟨site.arguments,site.stop⟩
def declaration (site : Site) (brace : Nat) : Span := ⟨site.keyword,brace+1⟩

def braceIndex (q : Code) (path : List Nat) (p : Pipe.Package) :=
  CallPosition.start q path + ((head p.cmds).length - 3)

theorem closing_body (cmds : List Param.Command) :
    ∃ initial, body cmds = initial ++ [.rc,.rp,.lp] := by
  induction cmds with
  | nil => exact ⟨[.ret,.x,.semi],rfl⟩
  | cons c cs ih =>
    obtain ⟨initial,h⟩ := ih
    exact ⟨operation c ++ initial,by rw [body,h,List.append_assoc]⟩

theorem closing_token (found : atPath q path = some (.call p args)) :
    (written q)[braceIndex q path p]? = some .rc := by
  apply segment_token found
  obtain ⟨initial,h⟩ := closing_body p.cmds
  rw [written,CallReader.surface,CallReader.emit,head,h,← List.append_assoc]
  generalize [CallReader.Token.lp,.function,.lp,.x,.rp,.lc,.strict,.semi] ++ initial = lead
  rw [List.append_assoc,List.length_append]
  change (lead ++ _)[lead.length + 3 - 3]? = _
  rw [Nat.add_sub_cancel,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

theorem closing_order (q : Code) (path : List Nat) (p : Pipe.Package) (args : List Code) :
    (marks q path p args).keyword < braceIndex q path p ∧
      braceIndex q path p < (marks q path p args).arguments := by
  have size : 8 ≤ (head p.cmds).length := by
    rw [head,List.length_append]
    exact Nat.le_add_right 8 _
  simp only [marks,braceIndex]
  omega

theorem call_bounds {site : Site} {brace : Nat} (ready : Indexed source doc)
    (found : atPath doc.tree path = some (.call p args))
    (seen : Located source doc (marks doc.tree path p args) site)
    (endAt : Anchor source doc (braceIndex doc.tree path p) .rc brace) :
    (expression site).Valid source ∧ (declaration site brace).Valid source ∧
    (arguments site).Valid source ∧
    (expression site).start < (declaration site brace).start ∧
    (declaration site brace).stop ≤ (arguments site).start := by
  have h := seen.order ready (marks_exact found).order
  have lt := closing_order doc.tree path p args
  have a := ready.ordered lt.1 seen.keyword endAt
  have b := ready.ordered lt.2 endAt seen.arguments
  have c := seen.stop
  simp only [Site.Ordered,Span.Valid,declaration,arguments,expression,Site.stop] at *
  omega

end JsProof.JSCert.Source.CallDiagnostic

#print axioms JsProof.JSCert.Source.CallDiagnostic.closing_body
#print axioms JsProof.JSCert.Source.CallDiagnostic.closing_token
#print axioms JsProof.JSCert.Source.CallDiagnostic.closing_order
#print axioms JsProof.JSCert.Source.CallDiagnostic.call_bounds
