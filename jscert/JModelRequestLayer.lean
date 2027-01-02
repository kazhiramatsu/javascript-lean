import FlowMachine

/-!
One expansion of an open program relative to a proposed relation for
its requests. Every finite machine execution satisfies any relation
closed under one expansion. No totality assumption is needed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.RequestLayer
open Flow
variable {W Q R A B : Type}
abbrev Spec (W Q R : Type) := Q → W → R → W → Prop

def Allows (rel : Spec W Q R) : Plan W Q R A → W → A → W → Prop
  | .done a,s,b,t => a = b ∧ s = t
  | .blocked _,_,_,_ => False
  | .read f,s,a,t => Allows rel (f s) s a t
  | .write v p,_,a,t => Allows rel p v a t
  | .request q f,s,a,t => ∃ r u, rel q s r u ∧ Allows rel (f r) u a t

variable {rel : Spec W Q R} {p : Plan W Q R A} {a : A} {b : B}
  {k : A → Plan W Q R B} {s t : W} {expand : Expansion W Q R}

theorem action {f : W → Option (A × W)} {msg : String} :
    Allows rel (.action f msg) s a t ↔ f s = some (a,t) := by
  rw [Plan.action,Allows]
  cases f s with
  | none => exact ⟨fun h => False.elim h,fun h => nomatch h⟩
  | some pair =>
    obtain ⟨v,u⟩ := pair
    rw [Option.some.injEq,Prod.mk.injEq]
    rfl

theorem send {q : Q} {r : R} :
    Allows rel (.send q) s r t ↔ rel q s r t := by
  rw [Plan.send,Allows]
  constructor
  · rintro ⟨x,u,hit,done⟩
    rw [Allows] at done
    obtain ⟨rfl,rfl⟩ := done
    exact hit
  · exact fun hit => ⟨_,_,hit,rfl,rfl⟩

theorem bind :
    Allows rel (p.bind k) s b t ↔ ∃ a u, Allows rel p s a u ∧ Allows rel (k a) u b t := by
  induction p generalizing s with
  | done v =>
    rw [Plan.bind]
    constructor
    · exact fun run => ⟨v,s,⟨rfl,rfl⟩,run⟩
    · rintro ⟨a,u,first,rest⟩
      rw [Allows] at first
      obtain ⟨rfl,rfl⟩ := first
      exact rest
  | blocked why =>
    constructor
    · intro bad
      exact False.elim bad
    · rintro ⟨_,_,bad,_⟩
      exact False.elim bad
  | read f ih => exact ih s
  | write v p ih => exact ih (s := v)
  | request q f ih =>
    rw [Plan.bind,Allows]
    constructor
    · rintro ⟨r,u,hit,rest⟩
      obtain ⟨a,v,one,more⟩ := (ih r).mp rest
      exact ⟨a,v,⟨r,u,hit,one⟩,more⟩
    · rintro ⟨a,v,first,rest⟩
      rw [Allows] at first
      obtain ⟨r,u,hit,one⟩ := first
      exact ⟨r,u,hit,(ih r).mpr ⟨_,_,one,rest⟩⟩

theorem induction_rule
    (closed : ∀ q s r t, Allows rel (expand q) s r t → rel q s r t)
    (run : Runs (plain expand) p s a t) : Allows rel p s a t := by
  induction run with
  | done => exact ⟨rfl,rfl⟩
  | read _ ih | write _ ih => exact ih
  | request _ _ _ sub tail => exact ⟨_,_,closed _ _ _ _ sub,tail⟩

end JsProof.JSCert.Registered.RequestLayer
