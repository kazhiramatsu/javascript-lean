import Test262HarnessArraySlots

/-!
The first length or indexed disagreement ends compareArray.
Walk is an ordered witness of each ordinary read, expected side first.
A successful result entails every index including elisions.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessArray
open Objects Values
open Objects.Assign (indexKey lengthKey)
open GeneratorMeta (ascii key num str flag V unpack repack guarded)
open TryCatch (World)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

def observes (h : World) (r : Receiver) (k : Nat) (v : V) :=
  Objects.get TryCatch.calls h r.id (indexKey k) (.object r.id) h.nodes.length =
    some (.normal v,h)

def probe (h : World) (a b : Receiver) (i : Nat) : Option Bool := do
  let y ← read h b.id (indexKey i)
  let x ← read h a.id (indexKey i)
  return HarnessSelf.equal y x

def sameAt (h : World) (a b : Receiver) (i : Nat) :=
  ∃ v, observes h b i v ∧ observes h a i v

def differentAt (h : World) (a b : Receiver) (i : Nat) :=
  ∃ x y, observes h b i y ∧ observes h a i x ∧ y ≠ x

theorem probe_sound {h a b i answer} (ok : probe h a b i = some answer) :
    (answer = true → sameAt h a b i) ∧ (answer = false → differentAt h a b i) := by
  unfold probe at ok
  obtain ⟨y,yRead,rest⟩ := unpack ok
  obtain ⟨x,xRead,result⟩ := unpack rest
  have eq : HarnessSelf.equal y x = answer := Option.some.inj result
  constructor
  · intro yes
    have aligned := (HarnessSelf.same_iff ..).mp (eq.trans yes)
    subst y
    exact ⟨_,read_get yRead,read_get xRead⟩
  · intro no
    refine ⟨x,y,read_get yRead,read_get xRead,?_⟩
    intro aligned
    cases ((HarnessSelf.same_iff ..).mpr aligned).symm.trans (eq.trans no)

def walk (h : World) (a b : Receiver) : Nat → Nat → Option Bool
  | _,0 => some true
  | i,n+1 => do
    let ok ← probe h a b i
    if ok then walk h a b (i+1) n else some false

inductive Walk (h : World) (a b : Receiver) : Nat → Nat → Bool → Prop where
  | done : Walk h a b i 0 true
  | mismatch : differentAt h a b i → Walk h a b i (n+1) false
  | next : sameAt h a b i → Walk h a b (i+1) n answer → Walk h a b i (n+1) answer

theorem walk_sound {h a b i n answer} (ok : walk h a b i n = some answer) :
    Walk h a b i n answer := by
  induction n generalizing i with
  | zero => cases ok; exact .done
  | succ n ih =>
    rw [walk] at ok
    obtain ⟨v,head,tail⟩ := unpack ok
    cases v with
    | true => exact .next ((probe_sound head).1 rfl) (ih tail)
    | false =>
      cases tail
      exact .mismatch ((probe_sound head).2 rfl)

theorem all_equal {h a b i n result} (run : Walk h a b i n result)
    (yes : result = true) :
    ∀ j, j < n → sameAt h a b (i+j) := by
  induction run with
  | done => intro j impossible; exact False.elim (Nat.not_lt_zero _ impossible)
  | mismatch => cases yes
  | @next i m _ here _ ih =>
    intro j js
    cases j with
    | zero => exact here
    | succ k =>
      have rest := ih yes k (Nat.lt_of_succ_lt_succ js)
      change sameAt h a b (Nat.succ i + k) at rest
      rw [Nat.succ_add] at rest
      exact rest

/-- The objects have immutable numeric lengths for the duration of
this call. The length mismatch branch performs no indexed Get. -/
def check (h : World) (a b : Receiver) : Option Bool := do
  sized h b
  sized h a
  if a.count = b.count then walk h a b 0 a.count else
    guard (decide (num b.count ≠ num a.count))
    return false

def Compared (h : World) (a b : Receiver) (result : Bool) :=
  Sized h b ∧ Sized h a ∧
  ((a.count = b.count ∧ Walk h a b 0 a.count result) ∨
    (num b.count ≠ num a.count ∧ result = false))

theorem compared {h a b answer} (ok : check h a b = some answer) :
    Compared h a b answer := by
  unfold check at ok
  obtain ⟨_,lenB,rest⟩ := unpack ok
  obtain ⟨_,lenA,branch⟩ := unpack rest
  refine ⟨length_ok lenB,length_ok lenA,?_⟩
  split at branch
  · rename_i eq
    exact .inl ⟨eq,walk_sound branch⟩
  · obtain ⟨_,ne,r⟩ := unpack branch
    exact .inr ⟨of_decide_eq_true (guarded ne),(Option.some.inj r).symm⟩

theorem covers {h a b} (ok : check h a b = some true) :
    a.count = b.count ∧ ∀ i, i < a.count → sameAt h a b i := by
  obtain ⟨_,_,cases⟩ := compared ok
  rcases cases with ⟨eq,run⟩|⟨_,no⟩
  · refine ⟨eq,fun i bound => ?_⟩
    have hit := all_equal run rfl i bound
    rw [Nat.zero_add] at hit
    exact hit
  · cases no

end JsProof.Test262.HarnessArray
