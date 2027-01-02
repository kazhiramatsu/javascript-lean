import JSourceCallDiagnosticArguments

/-!
A frame here describes a syntactic invocation. A call that is still
evaluating an argument has no executing function body yet.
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

structure Frame where
  path : List Nat
  site : Site
  brace : Nat
  actuals : List Span
  deriving Repr, DecidableEq

def Frame.call (f : Frame) := expression f.site
def Frame.function (f : Frame) := declaration f.site f.brace
def Frame.argumentList (f : Frame) := arguments f.site

def frame (doc : Document) (path : List Nat) : Option Frame := do
  let some (.call p args) := atPath doc.tree path | none
  let s ← locate doc path
  let brace ← byte doc (braceIndex doc.tree path p)
  let actuals ← gather doc path 0 args.length
  some ⟨path,s,brace,actuals⟩

structure Anchored (source : String) (doc : Document) (path : List Nat)
    (p : Pipe.Package) (args : List Code) (f : Frame) : Prop where
  path_eq : f.path = path
  found : atPath doc.tree path = some (.call p args)
  site : Located source doc (marks doc.tree path p args) f.site
  brace : Anchor source doc (braceIndex doc.tree path p) .rc f.brace
  actuals : Ranges source doc path args f.actuals

variable {f g : Frame}

theorem Anchored.result (h : Anchored source doc path p args f)
    (ready : Indexed source doc) : frame doc path = some f := by
  rw [frame,h.found]
  have run := (gather_iff ready h.found).mpr h.actuals
  simp only [h.site.result h.found,h.brace.position,run]
  rw [← h.path_eq]
  rfl

theorem frame_total (ready : Indexed source doc)
    (found : atPath doc.tree path = some (.call p args)) :
    ∃ f, frame doc path = some f ∧ Anchored source doc path p args f := by
  obtain ⟨s,_,site⟩ := ready.exists_site found
  obtain ⟨brace,hit⟩ := ready.anchor (closing_token found)
  obtain ⟨rs,_,all⟩ := gather_total ready found
  have h : Anchored source doc path p args ⟨path,s,brace,rs⟩ :=
    ⟨rfl,found,site,hit,all⟩
  exact ⟨_,h.result ready,h⟩

theorem frame_iff (ready : Indexed source doc)
    (found : atPath doc.tree path = some (.call p args)) :
    frame doc path = some f ↔ Anchored source doc path p args f := by
  obtain ⟨_,run,h⟩ := frame_total ready found
  exact ⟨fun eq => Option.some.inj (run.symm.trans eq) ▸ h,fun h => h.result ready⟩

theorem Anchored.valid (h : Anchored source doc path p args f)
    (ready : Indexed source doc) :
    f.call.Valid source ∧ f.function.Valid source ∧ f.argumentList.Valid source ∧
    f.call.start < f.function.start ∧ f.function.stop ≤ f.argumentList.start :=
  call_bounds ready h.found h.site h.brace

theorem Anchored.inj {p' args'} (h : Anchored source doc path p args f)
    (ready : Indexed source doc) (k : Anchored source doc alt p' args' g)
    (same : f.function.start = g.function.start) : path = alt ∧ f = g := by
  have eq := keyword_injective ready (h.site.result h.found) (k.site.result k.found) same
  subst alt
  exact ⟨rfl,Option.some.inj ((h.result ready).symm.trans (k.result ready))⟩

theorem Anchored.argument {p' args'} (h : Anchored source doc path p args f)
    (k : Anchored source doc (path ++ [i]) p' args' g) :
    f.actuals[i]? = some g.call := by
  have hit := (slot h.found i).symm.trans k.found
  obtain ⟨r,atI,seen⟩ := h.actuals.item hit
  have ran : operand doc (path ++ [i]) = some g.call :=
    Covers.result (q := .call p' args') ⟨g.site,k.site,rfl⟩ k.found
  exact atI.trans ((seen.result k.found).symm.trans ran)

end JsProof.JSCert.Source.CallDiagnostic

#print axioms JsProof.JSCert.Source.CallDiagnostic.Anchored.result
#print axioms JsProof.JSCert.Source.CallDiagnostic.frame_total
#print axioms JsProof.JSCert.Source.CallDiagnostic.frame_iff
#print axioms JsProof.JSCert.Source.CallDiagnostic.Anchored.valid
#print axioms JsProof.JSCert.Source.CallDiagnostic.Anchored.inj
#print axioms JsProof.JSCert.Source.CallDiagnostic.Anchored.argument
