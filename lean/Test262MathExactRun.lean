import Test262MathExactTerms

/-! Relational evaluation records primitive reads, operand order, conversions
and the branch used by each call. Expression trees contain no assignments. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.MathExact
open Values
open Objects.Assign (bind_some_iff)

inductive Converted : List Datum → List Number → Prop where
  | nil : Converted [] []
  | more (one : toNumber v = some y) (rest : Converted vs ys) : Converted (v::vs) (y::ys)

theorem converted {vs ys} (ok : convert vs = some ys) : Converted vs ys := by
  induction vs generalizing ys with
  | nil => cases ok; exact .nil
  | cons v vs ih =>
    rw [convert] at ok
    obtain ⟨x,one,ok⟩ := bind_some_iff.mp ok
    obtain ⟨xs,rest,eq⟩ := bind_some_iff.mp ok
    cases eq
    exact .more one (ih rest)

mutual
  inductive Evaluated (ρ : Env) : Term → Datum → Prop where
    | atom (read : a.value ρ = some d) : Evaluated ρ (.atom a) d
    | signed (arg : Evaluated ρ t d) (cast : toNumber d = some n) :
        Evaluated ρ (.signed neg t) (.number (if neg then n.negate else n))
    | binary (lhs : Evaluated ρ a x) (rhs : Evaluated ρ b y)
        (number : arithmetic op x y = some n) : Evaluated ρ (.binary op a b) (.number n)
    | call (args : ArgumentsEvaluated ρ xs vs) (cast : Converted (m.used vs) ns)
        (ran : Computes ns m y) : Evaluated ρ (.call m xs) (.number y)

  inductive ArgumentsEvaluated (ρ : Env) : Arguments → List Datum → Prop where
    | nil : ArgumentsEvaluated ρ .nil []
    | more (arg : Evaluated ρ t v) (rest : ArgumentsEvaluated ρ ts vs) :
        ArgumentsEvaluated ρ (.more t ts) (v::vs)
end

mutual
  theorem evaluated (ρ : Env) (t : Term) {d} (ok : eval ρ t = some d) : Evaluated ρ t d := by
    cases t with
    | atom a => rw [eval] at ok; exact .atom ok
    | signed neg t =>
      rw [eval] at ok
      obtain ⟨v,arg,ok⟩ := bind_some_iff.mp ok
      obtain ⟨n,cast,eq⟩ := bind_some_iff.mp ok
      cases eq
      exact .signed (evaluated ρ t arg) cast
    | binary op a b =>
      rw [eval] at ok
      obtain ⟨x,lhs,ok⟩ := bind_some_iff.mp ok
      obtain ⟨y,rhs,ok⟩ := bind_some_iff.mp ok
      obtain ⟨n,num,eq⟩ := bind_some_iff.mp ok
      cases eq
      exact .binary (evaluated ρ a lhs) (evaluated ρ b rhs) num
    | call m xs =>
      rw [eval] at ok
      obtain ⟨vs,args,ok⟩ := bind_some_iff.mp ok
      obtain ⟨ns,cast,ok⟩ := bind_some_iff.mp ok
      obtain ⟨n,ran,eq⟩ := bind_some_iff.mp ok
      cases eq
      exact .call (arguments_evaluated ρ xs args) (converted cast) (computed ran)

  theorem arguments_evaluated (ρ : Env) (xs : Arguments) {vs}
      (ok : values ρ xs = some vs) : ArgumentsEvaluated ρ xs vs := by
    cases xs with
    | nil => cases ok; exact .nil
    | more t ts =>
      rw [values] at ok
      obtain ⟨v,arg,ok⟩ := bind_some_iff.mp ok
      obtain ⟨ds,rest,eq⟩ := bind_some_iff.mp ok
      cases eq
      exact .more (evaluated ρ t arg) (arguments_evaluated ρ ts rest)
end

end JsProof.Test262.MathExact
