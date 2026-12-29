import Test262JSONReplacerArgumentsCall

/-! The helper reads length and every position of the two dense
three-element arrays. References are compared by identity. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONReplacerArguments
open Objects
open GeneratorMeta (V num)
open JSONMethodState (State)
open JSONCallback (World evaluate)
open JSONForwardWrite (read read_get)
open Objects.Assign (bind_some_iff indexKey lengthKey)
open ModuleJSON (acceptedGuard)

abbrev Triple := V × V × V

def tuple (s : State) (i : ObjectId) : Option Triple := do
  let len ← read s i lengthKey
  guard (decide (len = num 3))
  let a ← read s i (indexKey 0)
  let b ← read s i (indexKey 1)
  let c ← read s i (indexKey 2)
  return (a,b,c)

def AtKey (s : State) (i : ObjectId) (k : Key) (v : V) :=
  Get JSONReviver.noGetters s i k (.object i) s.nodes.length (.normal v,s)

def Tuple (s : State) (i : ObjectId) (xs : Triple) :=
  AtKey s i lengthKey (num 3) ∧ AtKey s i (indexKey 0) xs.1 ∧
    AtKey s i (indexKey 1) xs.2.1 ∧ AtKey s i (indexKey 2) xs.2.2

theorem observed {s i xs} (ok : tuple s i = some xs) : Tuple s i xs := by
  unfold tuple at ok
  obtain ⟨n,len,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,size,ok⟩ := bind_some_iff.mp ok
  obtain ⟨a,first,ok⟩ := bind_some_iff.mp ok
  obtain ⟨b,second,ok⟩ := bind_some_iff.mp ok
  obtain ⟨c,third,last⟩ := bind_some_iff.mp ok
  rw [of_decide_eq_true (acceptedGuard size)] at len
  cases last
  exact ⟨read_get len,read_get first,read_get second,read_get third⟩

structure Claim where
  index : Nat
  expected : JSONStringValue.Term
  deriving Repr, Lean.ToExpr

def verify (log : ObjectId) (w : World) (q : Claim) : Option World := do
  let .object i ← read w.heap log (indexKey q.index) | none
  let (.object j,t) ← evaluate w (.term q.expected) | none
  let actual ← tuple t.heap i
  let wanted ← tuple t.heap j
  guard (decide (actual = wanted))
  return t

def Compared (log : ObjectId) (w : World) (q : Claim) (t : World) :=
  ∃ i j xs,
    AtKey w.heap log (indexKey q.index) (.object i) ∧
    evaluate w (.term q.expected) = some (.object j,t) ∧
    Tuple t.heap i xs ∧ Tuple t.heap j xs

theorem compared {log w q t} (ok : verify log w q = some t) : Compared log w q t := by
  unfold verify at ok
  obtain ⟨v,got,ok⟩ := bind_some_iff.mp ok
  cases v with
  | primitive _ | symbol _ => cases ok
  | object i =>
    obtain ⟨⟨value,u⟩,expr,ok⟩ := bind_some_iff.mp ok
    cases value with
    | primitive _ | symbol _ => cases ok
    | object j =>
      obtain ⟨xs,actual,ok⟩ := bind_some_iff.mp ok
      obtain ⟨ys,wanted,ok⟩ := bind_some_iff.mp ok
      obtain ⟨_,same,ok⟩ := bind_some_iff.mp ok
      rw [← of_decide_eq_true (acceptedGuard same)] at wanted
      cases ok
      exact ⟨i,j,xs,read_get got,expr,observed actual,observed wanted⟩

def compareAll (log : ObjectId) : World → List Claim → Bool
  | _,[] => true
  | w,q::qs => match verify log w q with
    | some t => compareAll log t qs
    | none => false

inductive Comparisons (log : ObjectId) : World → List Claim → Prop where
  | nil : Comparisons log w []
  | cons : Compared log w q t → Comparisons log t qs → Comparisons log w (q::qs)

theorem comparisons {log w qs} (ok : compareAll log w qs = true) : Comparisons log w qs := by
  induction qs generalizing w with
  | nil => exact .nil
  | cons q qs ih =>
    rw [compareAll] at ok
    cases seen : verify log w q with
    | none => rw [seen] at ok;cases ok
    | some t =>
      rw [seen] at ok
      exact .cons (compared seen) (ih ok)

end JsProof.Test262.JSONReplacerArguments
