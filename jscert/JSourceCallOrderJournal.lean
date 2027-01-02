import JSourceCallVisitExamples

/-!
An ordered projection of the existing VM. Each transition contributes
exactly its current request and world, or nothing. The empty-stack
terminal configuration cannot take a further step.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallOrder
open Flow (Expansion Plan)
open Flow.VM (Config Stack Status step Trace start)
variable {W Q R A B : Type} {d : Expansion W Q R}
  {startAt mid finish last : Config W Q R A} {a b : A}
  {before after log more : List (Q × W)} {point : Q × W} {s u t : W}

def stamp : Config W Q R A → Option (Q × W)
  | .active (.request q _) w _ => some (q,w)
  | _ => none

inductive Journal {W Q R A : Type} (d : Expansion W Q R) :
    Config W Q R A → List (Q × W) → Config W Q R A → Prop where
  | here {c : Config W Q R A} : Journal d c [] c
  | next {c c' : Config W Q R A} {rest : List (Q × W)} {z : Config W Q R A} :
      step d c = .more c' → Journal d c' rest z →
      Journal d c ((stamp c).toList ++ rest) z

theorem Journal.trace (h : Journal d startAt log finish) : Trace d startAt finish := by
  induction h with
  | here => exact .refl
  | next edge _ ih => exact .next edge ih

theorem traced : Trace d startAt finish ↔ ∃ log, Journal d startAt log finish := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨_,.here⟩
    | next edge _ ih =>
      obtain ⟨_,path⟩ := ih
      exact ⟨_,.next edge path⟩
  · exact fun ⟨_,path⟩ => path.trace

theorem Journal.append (l : Journal d startAt log mid) (r : Journal d mid more finish) :
    Journal d startAt (log ++ more) finish := by
  induction l with
  | here => exact r
  | next edge _ ih => rw [List.append_assoc]; exact .next edge (ih r)

theorem Journal.unique (l : Journal d startAt log finish) (r : Journal d startAt more last)
    (halt : step d finish = .stopped a s) (stop : step d last = .stopped b t) :
    log = more ∧ finish = last ∧ a = b ∧ s = t := by
  induction l generalizing more last with
  | here =>
    cases r with
    | here => exact ⟨rfl,rfl,Status.stopped.inj (halt.symm.trans stop)⟩
    | next edge _ => cases halt.symm.trans edge
  | next edge _ ih =>
    cases r with
    | here => cases stop.symm.trans edge
    | next second rest =>
      cases Status.more.inj (edge.symm.trans second)
      obtain ⟨same,res⟩ := ih rest halt stop
      exact ⟨by rw [same],res⟩

theorem Journal.split_at (h : Journal d startAt log finish) (eq : log = before ++ point :: after) :
    ∃ c c', Journal d startAt before c ∧ stamp c = some point ∧ step d c = .more c' ∧
      Journal d c' after finish := by
  induction h generalizing before with
  | here => cases before <;> cases eq
  | @next c c' tail z edge rest ih =>
    cases item : stamp c with
    | none =>
      rw [item] at eq
      obtain ⟨a,b,path,more⟩ := ih eq
      refine ⟨a,b,?_,more⟩
      exact (show (stamp c).toList ++ before = before by rw [item]; rfl) ▸
        Journal.next edge path
    | some value =>
      rw [item] at eq
      cases before with
      | nil =>
        cases eq
        exact ⟨_,_,.here,item,edge,rest⟩
      | cons first before =>
        have parts : value = first ∧ tail = before ++ point :: after := List.cons.inj eq
        obtain ⟨a,b,path,more⟩ := ih parts.2
        refine ⟨a,b,?_,more⟩
        have put := Journal.next edge path
        rw [item,parts.1] at put
        exact put

end JsProof.JSCert.Source.CallOrder

#print axioms JsProof.JSCert.Source.CallOrder.Journal.trace
#print axioms JsProof.JSCert.Source.CallOrder.traced
#print axioms JsProof.JSCert.Source.CallOrder.Journal.append
#print axioms JsProof.JSCert.Source.CallOrder.Journal.unique
#print axioms JsProof.JSCert.Source.CallOrder.Journal.split_at
