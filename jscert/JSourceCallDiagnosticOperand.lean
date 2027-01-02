import JSourceCallDiagnosticRange

/-!
An argument is either the literal receiver expression or a complete
nested call. Positions are recovered using indices in the argument
list, so repeated spellings remain distinct occurrences.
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

open CallOrder (call_path leaf_path root_path)
variable {r : Span}

theorem path_append (q : Code) (path alt : List Nat) :
    atPath q (path ++ alt) = (atPath q path).bind (fun sub => atPath sub alt) := by
  induction path generalizing q with
  | nil => rw [List.nil_append,root_path]; rfl
  | cons i path ih =>
    cases q with
    | input => rw [List.cons_append,leaf_path,leaf_path]; rfl
    | call p args =>
      rw [List.cons_append,call_path,call_path]
      cases args[i]? with
      | none => rfl
      | some q => exact ih q

theorem slot (parent : atPath q path = some (.call p args)) (i : Nat) :
    atPath q (path ++ [i]) = args[i]? := by
  rw [path_append,parent,Option.bind_some,call_path]
  cases args[i]? with
  | none => rfl
  | some q => exact root_path q

theorem earlier_call (found : atPath q (path ++ i :: alt) = some child) :
    ∃ p args, atPath q path = some (.call p args) ∧ i < args.length := by
  rw [path_append] at found
  obtain ⟨parent,h,rest⟩ := Option.bind_eq_some_iff.mp found
  cases parent with
  | input => cases rest
  | call p args =>
    rw [call_path] at rest
    obtain ⟨_,e,_⟩ := Option.bind_eq_some_iff.mp rest
    exact ⟨p,args,h,(List.getElem?_eq_some_iff.mp e).choose⟩

def operand (doc : Document) (path : List Nat) : Option Span :=
  match atPath doc.tree path with
  | none => none
  | some .input => (byte doc (CallPosition.start doc.tree path)).map fun pos => ⟨pos,pos+4⟩
  | some (.call ..) => (locate doc path).map expression

def Covers (source : String) (doc : Document) (path : List Nat) (q : Code) (r : Span) : Prop :=
  match q with
  | .input => Anchor source doc (CallPosition.start doc.tree path) .self r.start ∧ r.stop = r.start + 4
  | .call p args =>
    ∃ s, Located source doc (marks doc.tree path p args) s ∧ expression s = r

theorem operand_total (ready : Indexed source doc) (found : atPath doc.tree path = some q) :
    ∃ r, operand doc path = some r ∧ Covers source doc path q r := by
  rw [operand,found]
  cases q with
  | input =>
    obtain ⟨pos,h⟩ := ready.anchor (segment_token (i := 0) (k := .self) found rfl)
    exact ⟨⟨pos,pos+4⟩,congrArg (Option.map _) h.position,h,rfl⟩
  | call p args =>
    obtain ⟨s,run,h⟩ := ready.exists_site found
    exact ⟨expression s,congrArg (Option.map _) run,s,h,rfl⟩

theorem Covers.result (seen : Covers source doc path q r)
    (found : atPath doc.tree path = some q) : operand doc path = some r := by
  rw [operand,found]
  cases q with
  | input =>
    obtain ⟨hit,stop⟩ := seen
    rw [hit.position,Option.map_some,← stop]
  | call p args =>
    obtain ⟨s,hit,rfl⟩ := seen
    rw [hit.result found,Option.map_some]

theorem Covers.valid (seen : Covers source doc path q r) (ready : Indexed source doc)
    (found : atPath doc.tree path = some q) : r.Valid source := by
  cases q with
  | input =>
    obtain ⟨hit,stop⟩ := seen
    rw [Span.Valid,stop]
    exact ⟨Nat.lt_add_of_pos_right (by decide),hit.bound⟩
  | call p args =>
    obtain ⟨s,hit,rfl⟩ := seen
    obtain ⟨_,brace⟩ := ready.anchor (closing_token found)
    exact (call_bounds ready found hit brace).1

theorem operand_iff (ready : Indexed source doc) (found : atPath doc.tree path = some q) :
    operand doc path = some r ↔ Covers source doc path q r := by
  obtain ⟨v,run,seen⟩ := operand_total ready found
  exact ⟨fun h => (Option.some.inj (run.symm.trans h)) ▸ seen, fun h => h.result found⟩

end JsProof.JSCert.Source.CallDiagnostic

#print axioms JsProof.JSCert.Source.CallDiagnostic.path_append
#print axioms JsProof.JSCert.Source.CallDiagnostic.slot
#print axioms JsProof.JSCert.Source.CallDiagnostic.earlier_call
#print axioms JsProof.JSCert.Source.CallDiagnostic.operand_total
#print axioms JsProof.JSCert.Source.CallDiagnostic.Covers.result
#print axioms JsProof.JSCert.Source.CallDiagnostic.Covers.valid
#print axioms JsProof.JSCert.Source.CallDiagnostic.operand_iff
