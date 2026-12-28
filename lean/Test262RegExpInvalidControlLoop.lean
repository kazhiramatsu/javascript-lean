import Test262RegExpInvalidControlRows
import ObjectIteratorResult

/-! A generator producing one code unit per candidate and a final
empty string. At each yield, IteratorStepValue reads done and value
from a new result object. Only the completed body resumes the producer.
A rejected candidate stays inside the current generator invocation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpInvalidControl
open Objects
open Values (Text)
open StringScripts (World)
open StringFlags (Realm)
open RegExpGlyph (Frame)
open RegExpContext (Literal Invoked)
open Objects.RegExpContext (Rule)
open Strings.Series (Sum Singleton addition single)
open Values (Number)

def emit (r : Realm) (v : Objects.Value) (done : Bool) : Realm :=
  {r with heap := (IteratorResult.create r.heap 0 v done).2}

def Emitted (r : Realm) (v : Objects.Value) (done : Bool) (t : Realm) : Prop :=
  t.scope = r.scope ∧ ∃ i, IteratorResult.Created r.heap 0 v done i t.heap ∧
    Get StringScripts.getter t.heap i IteratorResult.doneKey (.object i) 1
      (.normal (.primitive (.flag done)),t.heap) ∧
    (done = false → Get StringScripts.getter t.heap i IteratorResult.valueKey (.object i) 1
      (.normal v,t.heap))

theorem emitted {r : Realm} (old : Frame r.heap) (v : Objects.Value) (done : Bool) :
    Emitted r v done (emit r v done) ∧ Frame (emit r v done).heap := by
  have made := IteratorResult.created r.heap 0 v done
  have both := made.reads StringScripts.getter
  exact ⟨⟨rfl,_,made,both.2,fun _ => both.1⟩,old.grow _⟩

def Resumed (a : Body) (v : Option Nat) (r u : Realm) :=
  ∃ t, Emitted r (.primitive (.text (inputText v))) false t ∧ Executed a v t u

theorem resumed {a : Body} {r : Realm} (old : Frame r.heap)
    (d : 0 < a.divisor ∧ a.divisor ≤ 65536) (small : Small v)
    (ok : row a v = true) : ∃ u, Resumed a v r u ∧ Frame u.heap := by
  obtain ⟨made,more⟩ := emitted old (.primitive (.text (inputText v))) false
  obtain ⟨u,consumed,last⟩ := executed (r := emit r _ false) more d small ok
  exact ⟨u,⟨_,made,consumed⟩,last⟩

abbrev Choice := Option (Text × Literal)

def accepts (a : Body) (q : Choice) (n : Nat) : Bool :=
  match q with
  | none => row a (some n)
  | some (_,p) =>
    match invoke p.rule [n] with
    | some true => true
    | some false => row a (some n)
    | none => false

inductive Issued (a : Body) (n : Nat) : Choice → Realm → Realm → Prop where
  | direct : Resumed a (some n) r t → Issued a n none r t
  | skip : Filter s p [n] r true t → Issued a n (some (s,p)) r t
  | send : Filter s p [n] r false t → Resumed a (some n) t u → Issued a n (some (s,p)) r u

def Checked : Choice → Prop
  | none => True
  | some (s,p) => compile s = some p

theorem issued {r : Realm} {a : Body} (old : Frame r.heap)
    (d : 0 < a.divisor ∧ a.divisor ≤ 65536) (small : n < 65536)
    (checked : Checked q) (ok : accepts a q n = true) :
    ∃ u, Issued a n q r u ∧ Frame u.heap := by
  have one : Small (some n) := fun _ eq => (Option.some.inj eq) ▸ small
  cases q with
  | none =>
    obtain ⟨u,ran,more⟩ := resumed old d one ok
    exact ⟨u,.direct ran,more⟩
  | some pair =>
    obtain ⟨s,p⟩ := pair
    rw [accepts] at ok
    split at ok
    next yes =>
      obtain ⟨t,found,more⟩ := filter_call old (s := [n]) (pattern := s) (p := p) checked yes
      exact ⟨t,.skip found,more⟩
    next no =>
      obtain ⟨t,found,more⟩ := filter_call old (s := [n]) (pattern := s) (p := p) checked no
      obtain ⟨u,ran,last⟩ := resumed more d one ok
      exact ⟨u,.send found ran,last⟩
    next => cases ok

def scan (a : Body) (q : Choice) (n : Nat) : Nat → Bool
  | 0 => true
  | k+1 => accepts a q n && scan a q (n+1) k

theorem split_scan (a : Body) (q : Choice) (n k m : Nat) :
    scan a q n (k+m) = (scan a q n k && scan a q (n+k) m) := by
  induction k generalizing n with
  | zero => rw [Nat.zero_add];rfl
  | succ k ih =>
    rw [Nat.succ_add,scan,scan,ih,← Bool.and_assoc,Nat.succ_add,Nat.add_succ n k]

inductive Walk (a : Body) (q : Choice) (hi : Nat) : Nat → Realm → Realm → Prop where
  | done : (Number.ofNat n).le (.ofNat hi) = false → Walk a q hi n r r
  | next : (Number.ofNat n).le (.ofNat hi) = true → Singleton n → Issued a n q r t →
      Sum n 1 → Walk a q hi (n+1) t u → Walk a q hi n r u

set_option exponentiation.threshold 4096
theorem walked {a : Body} {r : Realm} (old : Frame r.heap)
    (d : 0 < a.divisor ∧ a.divisor ≤ 65536) (small : hi < 65536) (checked : Checked q)
    (length : n+k = hi+1) (ok : scan a q n k = true) :
    ∃ u, Walk a q hi n r u ∧ Frame u.heap := by
  have limit : hi ≤ 2^53 := Nat.le_trans (Nat.le_of_lt small) (by decide)
  induction k generalizing n r with
  | zero =>
    have eq : n = hi+1 := length
    refine ⟨r,.done ?_,old⟩
    rw [eq,Number.natural_le (Nat.le_trans small (by decide)) limit,
      decide_eq_false (Nat.not_succ_le_self _)]
  | succ k ih =>
    obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp ok
    have before : n ≤ hi := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (Nat.succ.inj length))
    have lt := Nat.lt_of_le_of_lt before small
    have go : (Number.ofNat n).le (.ofNat hi) = true := by
      rw [Number.natural_le (Nat.le_trans before limit) limit,decide_eq_true before]
    obtain ⟨t,step,more⟩ := issued old d lt checked first
    have len : n+1+k = hi+1 := by rw [Nat.succ_add,← Nat.add_succ,length]
    obtain ⟨u,rest,last⟩ := ih more len tail
    exact ⟨u,.next go (single lt) step (addition lt) rest,last⟩

end JsProof.Test262.RegExpInvalidControl
