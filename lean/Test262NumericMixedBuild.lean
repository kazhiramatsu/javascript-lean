import Test262NumericMixedArithmetic

/-!
An indexed read at every body step, preserving the actual text, value and power. Each activation starts anew with one initial power and an optional sign.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericMixed
open JsProof.Values
open NumericPrefix (Policy)
open NumericSpaces (checks Steps sequence entry)
open NumericRadix (Event signed)

def alphabet (p : Program) (k : Nat) : List Text :=
  if k%2 = 0 then p.even else p.odd

def step (p : Program) (i b k : Nat) (s : Store) : Option Store := do
  let u ← entry (alphabet p k) (k-2)
  if fits s i b k then return s.advance u i b k
  none

def Advanced (p : Program) (i b k : Nat) (s t : Store) :=
  ∃ u, entry (alphabet p k) (k-2) = some u ∧ fits s i b k = true ∧ t = s.advance u i b k

theorem advanced_iff : step p i b k s = some t ↔ Advanced p i b k s t := by
  rw [step,Advanced]
  cases h : entry (alphabet p k) (k-2) with
  | none =>
    exact ⟨fun e => (by cases e),fun ⟨_,e,_⟩ => by cases e⟩
  | some u =>
    cases f : fits s i b k with
    | false =>
      exact ⟨fun e => (by cases e),fun ⟨_,_,e,_⟩ => by cases e⟩
    | true =>
      constructor
      · intro e
        exact ⟨_,rfl,rfl,(Option.some.inj e).symm⟩
      · rintro ⟨_,e,_,rfl⟩
        cases e
        rfl

theorem Advanced.state (ok : Advanced p i b k s t) :
    ∃ h : k-2 < (alphabet p k).length,
      t.str = s.str ++ (alphabet p k)[k-2] ∧
      t.num = s.num + (term i b k).toNat*s.pow ∧ t.pow = s.pow*i ∧
      ExactNat t.num ∧ ExactNat t.pow := by
  obtain ⟨u,found,f,rfl⟩ := ok
  obtain ⟨h,e⟩ := NumericSpaces.selected found
  obtain ⟨_,_,_,_,_,_,_,num,pow,_⟩ := exact_updates f u
  exact ⟨h,by rw [e];rfl,
    rfl,rfl,num,pow⟩

def build (p : Program) (i b k : Nat) (s : Store) : Nat → Option Store
  | 0 => some s
  | n+1 => do
      let t ← step p i b k s
      build p i b (k+1) t n

inductive Built (p : Program) (i b : Nat) : Nat → Store → Nat → Store → Prop where
  | done : Built p i b k s 0 s
  | next : Advanced p i b k s t → Built p i b (k+1) t n z → Built p i b k s (n+1) z

theorem Built.unique (one : Built p i b k s n t) : build p i b k s n = some t := by
  induction one with
  | done => rfl
  | next step _ ih =>
    rw [build,advanced_iff.mpr step]
    exact ih

theorem built_iff : build p i b k s n = some t ↔ Built p i b k s n t := by
  refine ⟨?_,Built.unique⟩
  induction n generalizing k s with
  | zero =>
    intro eq
    cases eq
    exact .done
  | succ n ih =>
    rw [build]
    cases h : step p i b k s with
    | none => intro eq; cases eq
    | some u => exact fun eq => .next (advanced_iff.mp h) (ih eq)

theorem Built.final (ok : Built p i b k s (n+1) t) : ExactNat t.num ∧ ExactNat t.pow := by
  induction n generalizing k s with
  | zero =>
    cases ok with
    | next a rest =>
      cases rest
      obtain ⟨_,_,_,_,num,pow⟩ := a.state
      exact ⟨num,pow⟩
  | succ n ih =>
    cases ok with
    | next _ rest => exact ih rest

def seed (p : Program) (j : Nat) : Store := ⟨mark p j,0,1⟩

def result (p : Program) (i j : Nat) : Option Store :=
  if initialOK i j then
    build p i (start i j) (start i j) (seed p j) (i-start i j+1)
  else none

def Finished (p : Program) (i j : Nat) (s : Store) :=
  initialOK i j = true ∧
    Built p i (start i j) (start i j) (seed p j) (i-start i j+1) s

theorem result_iff : result p i j = some s ↔ Finished p i j s := by
  rw [result,Finished]
  split
  next ok => exact built_iff.trans ⟨fun h => ⟨ok,h⟩,And.right⟩
  next no => exact ⟨fun h => (by cases h),fun h => False.elim (no h.1)⟩

theorem Finished.counter (ok : Finished p i j s) :
    start i j + (i-start i j+1) = i+1 ∧ ExactNat s.num ∧ ExactNat s.pow := by
  have le := (of_decide_eq_true ok.1).2.2.2.1
  exact ⟨by rw [← Nat.add_assoc,Nat.add_sub_of_le le],ok.2.final⟩

end JsProof.Test262.NumericMixed
