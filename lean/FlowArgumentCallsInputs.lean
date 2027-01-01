import FlowArgumentCallsState

/-! Expansion pulls a dense source in order, including its terminal
    event. A missing binding stops the entire argument list. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ArgumentCallsComposition
open ArgumentCalls (V Actual Check Form Route Kind Selected Status)
open AsyncDelegate (Machine Step Turn)
open Flow (Runs)

open ArgumentCalls (Iteration drain evaluate evaluatePart Evaluated)

def spread : List V → Code (List V)
  | [] => .read fun _ => .done []
  | a :: xs => .read fun _ =>
    (spread xs).bind fun tail => .done (a :: tail)

def argument (arr : Option (List V)) : Actual → Code (List V)
  | .single v => .done [v]
  | .spread vs => spread vs
  | .binding => (fetch arr).bind spread

def inputs (arr : Option (List V)) : List Actual → Code (List V)
  | [] => .done []
  | x :: xs =>
    (argument arr x).bind fun first =>
      (inputs arr xs).bind fun rest => .done (first ++ rest)

theorem spread_exact (xs : List V) : Read (spread xs) (some (drain xs)) := by
  induction xs with
  | nil =>
    intro s ys t
    rw [spread,Runs.read_iff]
    exact Read.done
  | cons a xs ih =>
    intro s ys t
    rw [spread,Runs.read_iff,ih.follow]
    constructor
    · rintro ⟨ys,eq,last⟩
      cases eq
      exact Read.done.mp last
    · exact fun ok => ⟨_,rfl,Read.done.mpr ok⟩

theorem argument_exact (arr : Option (List V)) (x : Actual) :
    Read (argument arr x) (evaluatePart arr x) := by
  cases x with
  | single => exact Read.done
  | spread => exact spread_exact _
  | binding =>
    have eq : evaluatePart arr .binding = (arr >>= fun vs => some (drain vs)) := by
      cases arr <;> rfl
    rw [eq]
    rw [argument]
    apply Read.bind (Read.fetch arr)
    exact spread_exact

theorem inputs_exact (arr : Option (List V)) (terms : List Actual) :
    Read (inputs arr terms) (evaluate arr terms) := by
  induction terms with
  | nil => exact Read.done
  | cons x xs ih =>
    rw [inputs,evaluate]
    apply Read.bind (argument_exact _ _)
    intro first
    apply Read.bind ih
    exact fun _ => Read.done

variable {arr : Option (List V)} {xs ys : List V} {terms : List Actual} {s t : State}

theorem spread_iff :
    Runs machine (spread xs) s ys t ↔ Iteration xs ys ∧ s = t := by
  rw [spread_exact,Option.some.injEq,ArgumentCalls.drain_iff]

theorem inputs_iff :
    Runs machine (inputs arr terms) s xs t ↔ Evaluated arr terms xs ∧ s = t := by
  rw [inputs_exact,ArgumentCalls.evaluate_iff]

theorem inputs_append {left right : List Actual} :
    Runs machine (inputs arr (left ++ right)) s xs t ↔
      ∃ before after mid, Runs machine (inputs arr left) s before mid ∧
        Runs machine (inputs arr right) mid after t ∧ xs = before ++ after := by
  induction left generalizing xs with
  | nil =>
    constructor
    · intro h
      exact ⟨[],xs,s,.done,h,rfl⟩
    · rintro ⟨_,_,_,first,last,rfl⟩
      change Runs _ (.done []) _ _ _ at first
      cases first
      exact last
  | cons a left ih =>
    rw [List.cons_append,inputs,Read.follow (argument_exact _ _)]
    constructor
    · rintro ⟨headArgs,one,rest⟩
      obtain ⟨tail,u,many,done⟩ := Runs.bind_iff.mp rest
      cases done
      obtain ⟨before,after,mid,first,last,rfl⟩ := ih.mp many
      refine ⟨headArgs ++ before,after,mid,?_,last,(List.append_assoc ..).symm⟩
      rw [inputs,Read.follow (argument_exact _ _)]
      exact ⟨_,one,Runs.bind_iff.mpr ⟨_,_,first,.done⟩⟩
    · rintro ⟨before,after,mid,first,last,rfl⟩
      rw [inputs,Read.follow (argument_exact _ _)] at first
      obtain ⟨headArgs,one,more⟩ := first
      obtain ⟨prior,u,many,done⟩ := Runs.bind_iff.mp more
      cases done
      rw [List.append_assoc]
      exact ⟨_,one,Runs.bind_iff.mpr ⟨_,_,ih.mpr ⟨_,_,_,many,last,rfl⟩,.done⟩⟩

end JsProof.Test262.ArgumentCallsComposition
