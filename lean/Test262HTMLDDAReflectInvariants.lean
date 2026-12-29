import Test262HTMLDDAReflectEffects
import Test262HTMLDDAReflectIntegrity

/-! Every iteration uses the same proxy and target, including when
its defineProperty trap simply returns a falsy value. An affirmative
report on a frozen target must meet the post-trap invariants. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDAReflect
open Objects
open GeneratorMeta (V flag num str)

structure Attempt where
  answer : V
  k : Key
  value : V

def prepare (h : World) (a : Attempt) := scratch h (valueField a.value)

def repeated (h : World) : List Attempt → Option (Replies × World)
  | [] => some ([],h)
  | a::xs => do
    let (r,u) ← via ⟨none,a.answer⟩ (prepare h a) a.k
    let (rs,t) ← repeated u xs
    return (r::rs,t)

inductive Repeated : World → List Attempt → Replies → World → Prop where
  | nil : Repeated h [] [] h
  | cons : Via ⟨none,a.answer⟩ (prepare h a) a.k r u → Repeated u xs rs t →
      Repeated h (a::xs) (r::rs) t

def sequence (h : World) (xs : List Attempt) := (repeated h xs).map Prod.fst

theorem repeated_sound {h xs rs t} (ok : repeated h xs = some (rs,t)) :
    Repeated h xs rs t := by
  induction xs generalizing h rs with
  | nil => cases ok; exact .nil
  | cons a xs ih =>
    rw [repeated] at ok
    obtain ⟨⟨r,u⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨tail,v⟩,more,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    exact .cons (via_sound first) (ih more)

theorem sequence_sound {h xs rs} (ok : sequence h xs = some rs) :
    ∃ t, Repeated h xs rs t := by
  unfold sequence at ok
  cases hit : repeated h xs with
  | none => rw [hit] at ok; cases ok
  | some pair =>
    cases pair with
    | mk out t =>
      rw [hit] at ok
      cases ok
      exact ⟨t,repeated_sound hit⟩

def attempts (xs : List V) (v : V) := xs.map fun x => Attempt.mk x prop v

def results (xs : List V) (v : V) := sequence (realm plain) (attempts xs v)

def claims (result x y z : V) : List Attempt :=
  [⟨result,xKey,x⟩,⟨result,yKey,y⟩,⟨result,xKey,z⟩]

def claim (current answer x y z : V) : Option Replies := do
  let h ← locked .frozen (realm (row xKey current))
  sequence h (claims answer x y z)

theorem claimed {current answer x y z rs} (ok : claim current answer x y z = some rs) :
    ∃ h t, locked .frozen (realm (row xKey current)) = some h ∧
      Repeated h (claims answer x y z) rs t := by
  unfold claim at ok
  obtain ⟨h,ran,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨t,observed⟩ := sequence_sound ok
  exact ⟨h,t,ran,observed⟩

theorem branded_false {h u : World} {k d}
    (found : lookup h handler .define = (.normal (some methodId),u)) :
    attempt ⟨none,tagged⟩ h k d = some (.normal false,stamp u k d) :=
  falsy found truth.1

theorem known_falsy :
    [tagged,.undef,.primitive .null,.primitive (.big 0),flag false,str "",nan,negZero,num 0].all
      (fun x => !HTMLDDA.truth slot x) = true := rfl

end JsProof.Test262.HTMLDDAReflect
