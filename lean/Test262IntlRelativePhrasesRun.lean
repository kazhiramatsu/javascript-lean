import Test262IntlRelativePhrasesResult

/-!
An explicit first mismatching observation. The signed interpretation
passes the entire prefix before the first -1. The unsigned numerical
substitution passes all eight rows, including every later assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRelativePhrases
open Values Objects


open Intl.Phrase

def First (p : Program) :=
  ∃ r rs front c cs,
    p.rows = r::rs ∧ r.unit = .second ∧
    p.checks = front ++ c::cs ∧ front.map Check.input = firstSix ∧
    c.input = .minusOne ∧ (∀ a ∈ front, Holds .signed p r a) ∧ ¬Holds .signed p r c

theorem locate {xs : List Check} {n : Sample} {ns : List Sample} (pre : List Sample)
    (eq : xs.map Check.input = pre ++ n::ns) :
    ∃ front c cs, xs = front ++ c::cs ∧ front.map Check.input = pre ∧ c.input = n := by
  induction pre generalizing xs with
  | nil =>
    cases xs with
    | nil => cases eq
    | cons c cs =>
      exact ⟨[],c,cs,rfl,rfl,(List.cons.inj eq).1⟩
  | cons a as ih =>
    cases xs with
    | nil => cases eq
    | cons c cs =>
      rw [List.map_cons,List.cons_append] at eq
      have split := List.cons.inj eq
      obtain ⟨front,d,ds,x,y,z⟩ := ih split.2
      refine ⟨c::front,d,ds,?_,?_,z⟩
      · rw [x,List.cons_append]
      · rw [List.map_cons,split.1,y]

theorem inFront {a : Check} {front : List Check} (mem : a ∈ front) :
    a.input ∈ front.map Check.input := by
  induction mem with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem first {p : Program} (full : Complete .magnitude p)
    (rows : p.rows.map Row.unit = units)
    (order : p.checks.map Check.input = samples p.array) : First p := by
  cases hr : p.rows with
  | nil => rw [hr] at rows; cases rows
  | cons r rs =>
    have one : r ∈ p.rows := hr.symm ▸ List.Mem.head _
    rw [hr,List.map_cons,units] at rows
    have second := (List.cons.inj rows).1
    obtain ⟨front,c,cs,split,inputs,bad⟩ := locate (xs := p.checks)
      (n := .minusOne) (ns := ([.minusTwo,.minusTen,.minusThousand] : List Sample) ++
        if p.array then [Sample.fraction] else []) firstSix order
    refine ⟨r,rs,front,c,cs,hr,second,split,inputs,bad,?_,?_⟩
    · intro a mem
      have hit : a ∈ p.checks := by rw [split]; exact List.mem_append_left _ mem
      have clean := inFront mem
      rw [inputs] at clean
      unfold Holds
      rw [prefix_agreement p r.unit clean]
      exact full r one a hit
    · intro seen
      have hit : c ∈ p.checks := by rw [split]; exact List.mem_append_right _ (.head _)
      have matchAll := full r one c hit
      unfold Holds at seen matchAll
      have eq := Option.some.inj (seen.symm.trans matchAll)
      rw [second,bad] at eq
      exact distinct _ _ eq

theorem failed {p : Program} (h : First p) : ¬Complete .signed p := by
  obtain ⟨r,rs,front,c,cs,hr,_,hc,_,_,_,failure⟩ := h
  intro signed
  apply failure
  exact signed r (hr.symm ▸ List.Mem.head _) c (by
    rw [hc]; exact List.mem_append_right _ (.head _))

structure Passed (p : Program) : Prop where
  rows : p.rows.map Row.unit = units
  order : p.checks.map Check.input = samples p.array
  withMagnitude : Complete .magnitude p
  firstMismatch : First p
  signedRefuted : ¬Complete .signed p

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true] at ok
  have rows := of_decide_eq_true ok.1.1
  have order := of_decide_eq_true ok.1.2
  have yes := complete ok.2
  have no := first yes rows order
  exact ⟨rows,order,yes,no,failed no⟩

end JsProof.Test262.IntlRelativePhrases
