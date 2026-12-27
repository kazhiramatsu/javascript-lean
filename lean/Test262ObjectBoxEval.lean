import Test262ObjectBoxRun

/-!
Compositional evaluation witnesses include the actual ToObject plan,
constructor branch, post-state and result. The right operand runs only
after the left has produced its value and, for &&, only on a truthy value.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectBox
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Converted (h : World) (mode : Boxing.Mode) (v : V)
    (result : Objects.Completion ObjectId) (t : World) : Prop :=
  ∃ r, Boxing.Executes realm h mode v r ∧ r.result = result ∧
    t = record r.heap (.convert mode v result)

def Applied (h : World) (mode : Boxing.Mode) (v x : V) (t : World) : Prop :=
  ∃ id, x = .object id ∧ Converted h mode v (.normal id) t

variable {h t : World} {mode : Boxing.Mode} {v x : V}
  {result : Objects.Completion ObjectId}

theorem convert_iff : convert h mode v = some (result,t) ↔ Converted h mode v result t := by
  rw [convert]
  constructor
  · intro ok
    obtain ⟨r,ran,ok⟩ := unpack ok
    cases ok
    exact ⟨r,Boxing.run_iff.mp ran,rfl,rfl⟩
  · rintro ⟨r,ran,rfl,rfl⟩
    exact repack (Boxing.run_iff.mpr ran) rfl

theorem apply_iff : applyObject h mode v = some (x,t) ↔ Applied h mode v x t := by
  rw [applyObject]
  constructor
  · intro ok
    obtain ⟨⟨result,u⟩,converted,ok⟩ := unpack ok
    cases result with
    | normal i => cases ok; exact ⟨i,rfl,convert_iff.mp converted⟩
    | _ => cases ok
  · rintro ⟨i,rfl,ran⟩
    exact repack (convert_iff.mpr ran) rfl

def Evaluates (h : World) : Term → V → World → Prop
  | .construct m arg _,x,t =>
    ∃ v u, Evaluates h arg v u ∧ Applied u m v x t
  | .inspect op arg,x,t =>
    ∃ v u, Evaluates h arg v u ∧ view u op v = some (x,t)
  | .combine op lhs rhs,x,t =>
    ∃ a u, Evaluates h lhs a u ∧
      if bypass op a then x = a ∧ t = u
      else ∃ b, Evaluates u rhs b t ∧ binary t op a b = some x
  | term,x,t => evaluate h term = some (x,t)

theorem evaluate_iff {e : Term} : evaluate h e = some (x,t) ↔ Evaluates h e x t := by
  induction e generalizing h x t with
  | construct mode arg extra ih =>
    rw [evaluate,Evaluates]
    constructor
    · intro ok
      obtain ⟨⟨v,u⟩,input,output⟩ := unpack ok
      exact ⟨v,u,ih.mp input,apply_iff.mp output⟩
    · rintro ⟨v,u,input,output⟩
      exact repack (ih.mpr input) (apply_iff.mpr output)
  | inspect op arg ih =>
    rw [evaluate,Evaluates]
    constructor
    · intro ok
      obtain ⟨⟨v,u⟩,input,output⟩ := unpack ok
      exact ⟨v,u,ih.mp input,output⟩
    · rintro ⟨v,u,input,output⟩
      exact repack (ih.mpr input) output
  | combine op lhs rhs ihL ihR =>
    rw [evaluate,Evaluates]
    constructor
    · intro ok
      obtain ⟨⟨a,u⟩,left,ok⟩ := unpack ok
      dsimp only at ok
      refine ⟨a,u,ihL.mp left,?_⟩
      cases skip : bypass op a with
      | true =>
        rw [skip] at ok
        cases ok
        exact ⟨rfl,rfl⟩
      | false =>
        rw [skip] at ok
        obtain ⟨⟨b,y⟩,right,ok⟩ := unpack ok
        obtain ⟨z,combined,ok⟩ := unpack ok
        cases ok
        exact ⟨b,ihR.mp right,combined⟩
    · rintro ⟨a,u,left,ok⟩
      refine repack (ihL.mpr left) ?_
      dsimp only
      cases skip : bypass op a with
      | true =>
        rw [skip] at ok
        obtain ⟨rfl,rfl⟩ := ok
        rfl
      | false =>
        rw [skip] at ok
        obtain ⟨b,right,combined⟩ := ok
        exact repack (ihR.mpr right) (repack combined rfl)
  | _ => rfl

theorem Evaluates.deterministic {e : Term} {y u}
    (a : Evaluates h e x t) (b : Evaluates h e y u) : x = y ∧ t = u := by
  have eq := Option.some.inj ((evaluate_iff.mpr a).symm.trans (evaluate_iff.mpr b))
  exact Prod.mk.inj eq
end JsProof.Test262.ObjectBox
