import JSourceCallDiagnosticOperand

/-!
Keep one exact expression range per actual argument, including an
empty vector for a zero-argument invocation. Encountering a missing
position halts the whole operation without dropping the argument.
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

variable {rs ts : List Span} {r t : Span}

def gather (doc : Document) (path : List Nat) (fromIndex : Nat) :
    Nat → Option (List Span)
  | 0 => some []
  | n+1 => do
    let first ← operand doc (path ++ [fromIndex])
    let rest ← gather doc path (fromIndex+1) n
    some (first :: rest)

structure Ranges (source : String) (doc : Document) (path : List Nat)
    (args : List Code) (rs : List Span) : Prop where
  size : rs.length = args.length
  item : ∀ {i q}, args[i]? = some q →
    ∃ r, rs[i]? = some r ∧ Covers source doc (path ++ [i]) q r

theorem gather_from (ready : Indexed source doc)
    (found : atPath doc.tree path = some (.call p args))
    (size : i+n = args.length) :
    ∃ rs, gather doc path i n = some rs ∧ rs.length = n ∧
      ∀ {j q}, args[i+j]? = some q →
        ∃ r, rs[j]? = some r ∧ Covers source doc (path ++ [i+j]) q r := by
  induction n generalizing i with
  | zero =>
    refine ⟨[],rfl,rfl,?_⟩
    intro j q hit
    have := (List.getElem?_eq_some_iff.mp hit).choose
    omega
  | succ n ih =>
    have hi : i < args.length := by omega
    have h : args[i]? = some args[i] := List.getElem?_eq_getElem hi
    obtain ⟨first,run,seen⟩ := operand_total ready ((slot found i).trans h)
    obtain ⟨tail,back,len,all⟩ := ih (i := i+1) (by omega)
    refine ⟨first :: tail,by rw [gather,run,back]; rfl,by rw [List.length_cons,len],?_⟩
    intro j q hit
    cases j with
    | zero =>
      cases Option.some.inj (h.symm.trans hit)
      exact ⟨first,rfl,seen⟩
    | succ j =>
      rw [show i+j.succ = i+1+j by omega] at hit ⊢
      exact all hit

theorem gather_total (ready : Indexed source doc)
    (found : atPath doc.tree path = some (.call p args)) :
    ∃ rs, gather doc path 0 args.length = some rs ∧ Ranges source doc path args rs := by
  obtain ⟨rs,run,len,all⟩ := gather_from (i := 0) ready found (Nat.zero_add _)
  simp only [Nat.zero_add] at all
  exact ⟨rs,run,len,all⟩

theorem Ranges.unique (h : Ranges source doc path args rs)
    (found : atPath doc.tree path = some (.call p args))
    (other : Ranges source doc path args ts) : rs = ts := by
  apply List.ext_getElem?
  intro i
  cases hit : args[i]? with
  | none =>
    have len := List.getElem?_eq_none_iff.mp hit
    rw [List.getElem?_eq_none (h.size ▸ len),List.getElem?_eq_none (other.size ▸ len)]
  | some q =>
    obtain ⟨r,hr,a⟩ := h.item hit
    obtain ⟨t,ht,b⟩ := other.item hit
    have child := (slot found i).trans hit
    rw [hr,ht]
    exact (a.result child).symm.trans (b.result child)

theorem Ranges.valid (h : Ranges source doc path args rs)
    (ready : Indexed source doc) (found : atPath doc.tree path = some (.call p args))
    (hit : rs[i]? = some r) : r.Valid source := by
  have bound := (List.getElem?_eq_some_iff.mp hit).choose
  have item := List.getElem?_eq_getElem (h.size ▸ bound : i < args.length)
  obtain ⟨_,hr,a⟩ := h.item item
  cases Option.some.inj (hr.symm.trans hit)
  exact a.valid ready ((slot found i).trans item)

theorem gather_iff (ready : Indexed source doc)
    (found : atPath doc.tree path = some (.call p args)) :
    gather doc path 0 args.length = some rs ↔ Ranges source doc path args rs := by
  obtain ⟨ts,run,h⟩ := gather_total ready found
  rw [run]
  exact ⟨fun eq => Option.some.inj eq ▸ h,fun b => congrArg some (h.unique found b)⟩

end JsProof.JSCert.Source.CallDiagnostic

#print axioms JsProof.JSCert.Source.CallDiagnostic.gather_from
#print axioms JsProof.JSCert.Source.CallDiagnostic.gather_total
#print axioms JsProof.JSCert.Source.CallDiagnostic.Ranges.unique
#print axioms JsProof.JSCert.Source.CallDiagnostic.Ranges.valid
#print axioms JsProof.JSCert.Source.CallDiagnostic.gather_iff
