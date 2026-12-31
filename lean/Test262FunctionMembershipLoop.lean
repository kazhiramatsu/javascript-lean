import Test262FunctionMembershipArrays

/-! The first loop applies both operators. The second loop uses call with each primitive as its this value. The observed results are separate assertion parameters. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionMembership
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight truth tag Picked ordinary hooks readAt)

inductive Operators (a b : Bool) : List V → Prop
  | stop : Operators a b []
  | next {v vs} :
    instanceOps.Applied initial v (.object fnCtor) (.normal a,initial) →
    instanceOps.Applied initial v (.object objCtor) (.normal b,initial) →
    Operators a b vs → Operators a b (v::vs)

inductive Explicit (a : Bool) : List V → Prop
  | stop : Explicit a []
  | next {v vs} : HasInstance.ResultOf base initial v (.object objCtor) (.normal a,initial) →
    Explicit a vs → Explicit a (v::vs)

theorem observed (xs : List Atom) :
    Operators false false (xs.map Atom.value) ∧ Explicit false (xs.map Atom.value) := by
  induction xs with
  | nil => exact ⟨.stop,.stop⟩
  | cons a _ ih =>
    exact ⟨.next (primitive a fnCtor rfl (get_iff.mpr rfl))
      (primitive a objCtor rfl (get_iff.mpr rfl)) ih.1,.next (nonobject a) ih.2⟩

structure Limits where
  xs : List Atom
  left : Bool
  right : Bool
  direct : Bool
  typeError : Bool
  answer : Bool
  value : Atom
  expected : Bool
  deriving Lean.ToExpr

def Limits.check (p : Limits) :=
  decide (visit p.xs = some (p.xs.map Atom.value)) &&
    decide ((p.left,p.right,p.direct,p.typeError,p.answer) =
      (false,false,false,true,p.expected))

def Checks (p : Limits) :=
  Traversed p.xs ∧ Operators p.left p.right (p.xs.map Atom.value) ∧ p.typeError = true ∧
  instanceOps.Applied initial (.object localFn) (.object empty) (.typeError,initial) ∧
  (custom p.answer).Applied user p.value.value (.object 15) (.normal p.expected,user) ∧
  Explicit p.direct (p.xs.map Atom.value)

theorem limits {p : Limits} (ok : p.check = true) : Checks p := by
  obtain ⟨xs,a,b,c,d,e,v,f⟩ := p
  obtain ⟨reach,all⟩ := Bool.and_eq_true_iff.mp ok
  have h : (a,b,c,d,e) = (false,false,false,true,f) := of_decide_eq_true all
  cases h
  exact ⟨traversed (of_decide_eq_true reach),(observed xs).1,rfl,missing.2.2,
    (overridden _ _).2.2,(observed xs).2⟩

end JsProof.Test262.FunctionMembership
