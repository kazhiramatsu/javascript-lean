import JSourceCallDiagnosticLoop

/-!
Count each permitted request once, then stop at the first denial.
The index is in the actual VM request log. The annotation at precisely
this index disambiguates repeated conditions with identical states.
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

open CallOrder (earlier emitted point)
variable {d : Detail} {log : List Detail}

def permitted (accepts : Rule) (d : Detail) := accepts d.probe.request d.probe.state

def pick (accepts : Rule) (count : Nat) : List Detail → Option (Nat × Detail)
  | [] => none
  | d :: tail =>
    if permitted accepts d then pick accepts (count+1) tail
    else some (count,d)

theorem count (accepts : Rule) (i : Nat) (log : List Detail) :
    pick accepts i log =
      (log.find? fun d => !permitted accepts d).map
        (fun d => (i + (log.takeWhile (permitted accepts)).length,d)) := by
  induction log generalizing i with
  | nil => rfl
  | cons d rest ih =>
    cases ok : permitted accepts d
    · rw [pick,ite_eq_right (Bool.eq_false_iff.mp ok),List.find?_cons,List.takeWhile_cons]
      simp [ok]
    · rw [pick,ite_eq_left ok,ih,List.find?_cons,List.takeWhile_cons]
      simp only [ok,Bool.not_true,↓reduceIte,List.length_cons]
      rw [show i+1+(rest.takeWhile (permitted accepts)).length =
        i+((rest.takeWhile (permitted accepts)).length+1) by omega]

theorem take_at (h : (log.find? fun d => !permitted accepts d) = some d) :
    log[(log.takeWhile (permitted accepts)).length]? = some d := by
  induction log with
  | nil => cases h
  | cons hd tl ih =>
    rw [List.find?_cons] at h
    rw [List.takeWhile_cons]
    cases ok : permitted accepts hd <;> rw [ok] at h
    · exact h
    · exact ih h

def select (accepts : Rule) (n : Nat) (q : Code) (x : Flow.Val) (s : Flow.World) :=
  pick accepts 0 (traces q n x s)

theorem time :
    (earlier accepts q n x s).length =
      ((traces q n x s).takeWhile (permitted accepts)).length := by
  rw [earlier,emitted,← traces_map,List.map_map,List.takeWhile_map,List.length_map]
  rfl

theorem selected (accepts : Rule) (n : Nat) (q : Code) (x : Flow.Val) (s : Flow.World) :
    select accepts n q x s = (CallPosition.first accepts n q x s).map
      (fun d => ((earlier accepts q n x s).length,d)) := by
  rw [select,count,Nat.zero_add,time]
  rfl

structure Denial (accepts : Rule) (q : Code) (n : Nat) (x : Flow.Val) (s : Flow.World)
    (i : Nat) (d : Detail) : Prop where
  first : First accepts q n x s d.probe
  index_eq : i = (earlier accepts q n x s).length
  exact_test : (traces q n x s)[i]? = some d

theorem select_sound (run : select accepts n q x s = some (i,d)) :
    Denial accepts q n x s i d := by
  rw [selected] at run
  obtain ⟨_,found,h⟩ := Option.map_eq_some_iff.mp run
  cases h
  refine ⟨CallOrder.first_iff.mp ?_,rfl,?_⟩
  · rw [← first_map,found]; rfl
  · rw [time]; exact take_at found

theorem select_none :
    select accepts n q x s = none ↔ CallVisit.scan accepts n q x s = none := by
  rw [selected,← first_map]
  cases CallPosition.first accepts n q x s <;> simp

theorem select_iff :
    select accepts n q x s = some (i,d) ↔ Denial accepts q n x s i d := by
  refine ⟨select_sound,fun h => ?_⟩
  cases run : select accepts n q x s with
  | none =>
    have hit := CallOrder.first_iff.mpr h.first
    rw [select_none.mp run] at hit
    cases hit
  | some pair =>
    obtain ⟨j,e⟩ := pair
    have other := select_sound run
    have idx := other.index_eq.trans h.index_eq.symm
    subst j
    rw [Option.some.inj (other.exact_test.symm.trans h.exact_test)]

end JsProof.JSCert.Source.CallDiagnostic

#print axioms JsProof.JSCert.Source.CallDiagnostic.count
#print axioms JsProof.JSCert.Source.CallDiagnostic.take_at
#print axioms JsProof.JSCert.Source.CallDiagnostic.time
#print axioms JsProof.JSCert.Source.CallDiagnostic.selected
#print axioms JsProof.JSCert.Source.CallDiagnostic.select_sound
#print axioms JsProof.JSCert.Source.CallDiagnostic.select_none
#print axioms JsProof.JSCert.Source.CallDiagnostic.select_iff
