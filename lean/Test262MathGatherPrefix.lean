import ObjectStringConversion

/-!
A conversion prefix is indexed by the incoming and outgoing heap. An abrupt conversion fixes both the completion and the post-state for any untouched suffix. The math algorithm only sees a complete list of numeric arguments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathGather
open JsProof.Values JsProof.Objects
abbrev Val := Objects.Value

variable {S : Type}

def One (ops : Strings.Ops S) (h : Heap S) (v : Val) :=
  Strings.Coerced ops h v .number ops.codec.asNumber

def collect (ops : Strings.Ops S) (h : Heap S) : List Val → Option (Outcome S (List Number))
  | [] => some (.normal [],h)
  | x::tail => (Strings.toNumber ops h x).bind fun one =>
    one.bind fun n t => (collect ops t tail).map (Outcome.map (n :: ·))

inductive Prefix (ops : Strings.Ops S) : Heap S → List Val → List Number → Heap S → Prop
  | nil : Prefix ops h [] [] h
  | more : One ops h x (.normal n,t) → Prefix ops t xs ns u →
      Prefix ops h (x::xs) (n::ns) u

inductive Gathered (ops : Strings.Ops S) :
    Heap S → List Val → Outcome S (List Number) → Prop
  | done : Prefix ops h xs ns t → Gathered ops h xs (.normal ns,t)
  | typeError : Prefix ops h xs ns t → One ops t v (.typeError,u) →
      Gathered ops h (xs ++ v::ys) (.typeError,u)
  | thrown : Prefix ops h xs ns t → One ops t v (.throwValue e,u) →
      Gathered ops h (xs ++ v::ys) (.throwValue e,u)

variable {ops : Strings.Ops S} {h t u : Heap S} {v : Val}
  {xs ys : List Val} {ns : List Number} {out : Outcome S (List Number)}

theorem one_iff : Strings.toNumber ops h v = some x ↔ One ops h v x := Strings.coerce_iff

theorem Prefix.length (ok : Prefix ops h xs ns u) : ns.length = xs.length := by
  induction ok with
  | nil => rfl
  | more _ _ ih => exact congrArg Nat.succ ih

theorem Gathered.prepend (head : One ops h v (.normal n,t))
    (tail : Gathered ops t xs out) : Gathered ops h (v::xs) (out.map (n :: ·)) := by
  cases tail with
  | done p => exact .done (.more head p)
  | typeError p bad => exact .typeError (.more head p) bad
  | thrown p bad => exact .thrown (.more head p) bad

theorem Prefix.complete (p : Prefix ops h xs ns t) : collect ops h xs = some (.normal ns,t) := by
  induction p with
  | nil => rfl
  | more a _ ih =>
    rw [collect,one_iff.mpr a]
    dsimp only [Option.bind,Outcome.bind]
    rw [ih]
    rfl

theorem Prefix.stop (p : Prefix ops h xs ns t)
    (q : One ops t v (.typeError,u) ∨ One ops t v (.throwValue e,u)) (ys : List Val) :
    collect ops h (xs ++ v::ys) =
      (Strings.toNumber ops t v).map (Outcome.map fun _ => ([] : List Number)) := by
  induction p with
  | nil =>
    rcases q with a | b
    · rw [List.nil_append,collect,one_iff.mpr a]; rfl
    · rw [List.nil_append,collect,one_iff.mpr b]; rfl
  | more head _ ih =>
    rw [List.cons_append,collect,one_iff.mpr head]
    dsimp only [Option.bind,Outcome.bind]
    rw [ih q]
    rcases q with a | b
    · rw [one_iff.mpr a]; rfl
    · rw [one_iff.mpr b]; rfl

theorem Gathered.run (ok : Gathered ops h xs out) : collect ops h xs = some out := by
  cases ok with
  | done p => exact p.complete
  | typeError p a => rw [p.stop (e:=.undef) (.inl a),one_iff.mpr a]; rfl
  | thrown p a => rw [p.stop (.inr a),one_iff.mpr a]; rfl

theorem collect_iff : collect ops h xs = some out ↔ Gathered ops h xs out := by
  refine ⟨?_,Gathered.run⟩
  induction xs generalizing h out with
  | nil => intro ok; cases ok; exact .done .nil
  | cons x xs ih =>
    intro ok
    rw [collect] at ok
    obtain ⟨⟨ret,t⟩,one,rest⟩ := Assign.bind_some_iff.mp ok
    have a := one_iff.mp one
    cases ret with
    | typeError => cases rest; exact .typeError .nil a
    | throwValue => cases rest; exact .thrown .nil a
    | normal n =>
      obtain ⟨mid,hit,rfl⟩ := Assign.map_some rest
      exact Gathered.prepend a (ih hit)

theorem Gathered.deterministic (p : Gathered ops h xs out) (q : Gathered ops h xs other) :
    out = other := Option.some.inj (p.run.symm.trans q.run)

def values (xs : List Number) : List Val := xs.map (fun x => .primitive (.number x))

theorem numbers (ops : Strings.Ops S) (h : Heap S) (xs : List Number) :
    Prefix ops h (values xs) xs h := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .more (one_iff.mp rfl) ih

end JsProof.Test262.MathGather
