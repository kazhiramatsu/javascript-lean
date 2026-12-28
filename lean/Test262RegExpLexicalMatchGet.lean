import Test262RegExpLexicalMatchValue
import Test262Assert

/-! Read both sides from the current environment. Array observations
use [[Get]] and preserve object identity. Test262 SameValue reduces to
equality of the modeled primitive values or receiver identifiers. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpLexicalMatch
open Objects
open TopLevel (Env)
open StringScripts (World getter)

def project (h : World) (v : Objects.Value) : Option Objects.Key → Option Objects.Value
  | none => some v
  | some k => do
    let .object i := v | none
    let (a,_) ← StringMutation.read h i k
    return a

inductive Projected (h : World) : Objects.Value → Option Objects.Key → Objects.Value → Prop where
  | self : Projected h v none v
  | field : Get getter h i k (.object i) 3 (.normal a,h) →
      Projected h (.object i) (some k) a

theorem projected (ok : project h v field = some a) : Projected h v field a := by
  cases field with
  | none => cases ok;exact .self
  | some k =>
    cases v with
    | primitive | symbol => cases ok
    | object i =>
      obtain ⟨⟨x,t⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
      have eq := RegExpExecReuse.preserved hit
      subst t
      cases done
      exact .field (StringMutation.read_iff.mp hit)

def same : Objects.Value → Objects.Value → Bool
  | .primitive a,.primitive b => Harness.same a b
  | .symbol i,.symbol j | .object i,.object j => decide (i = j)
  | _,_ => false

theorem same_iff : same a b = true ↔ a = b := by
  cases a <;> cases b <;> simp only [same,Harness.same_iff,decide_eq_true_iff,
    Value.primitive.injEq,Value.object.injEq,Value.symbol.injEq,reduceCtorEq]

def confirm (e : Env) (u : Store) (o : Observation) : Option Bool := do
  let v ← localValue e o.name
  let a ← project u.realm.heap v o.field
  let b ← eval e o.expected
  return decide (same a b = o.equal)

def Confirmed (strict : Bool) (e : Env) (u : Store) (o : Observation) :=
  ∃ v a b, Local strict e o.name v ∧ Projected u.realm.heap v o.field a ∧
    Evaluated strict e o.expected b ∧ (a = b ↔ o.equal = true)

theorem confirmed (strict : Bool) (ok : confirm e u o = some true) :
    Confirmed strict e u o := by
  obtain ⟨v,read,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨a,seen,more⟩ := Assign.bind_some_iff.mp more
  obtain ⟨b,got,done⟩ := Assign.bind_some_iff.mp more
  have equal : same a b = o.equal := of_decide_eq_true (Option.some.inj done)
  exact ⟨v,a,b,local_iff.mp read,projected seen,evaluated strict got,by rw [← equal,same_iff]⟩

end JsProof.Test262.RegExpLexicalMatch
