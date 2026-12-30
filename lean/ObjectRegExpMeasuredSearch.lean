import ObjectRegExpMeasuredMatcher

/-! RegExpBuiltinExec search without the global and sticky flags.
A skipped trail surrogate cannot start a Unicode match. A successful
candidate bounds the whole match and every participating capture.
The same spans determine both text and index-array observations. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2300000

namespace JsProof.Objects.RegExpMeasured
open Values (Text)
open RegExpIndices (Span)
open RegExpNames (Names)
open RegExpTracks (State Matcher Continuation Reply Forward Hit portion)

open RegExpTracks (text_slot)

structure Rule where
  body : Term
  unicode : Bool
  indices : Bool
  deriving Lean.ToExpr, Repr

def Rule.names (p : Rule) : Names := p.body.names
def Rule.layout (p : Rule) := p.body.skeleton.layout

def attempt (s : Text) (p : Rule) (i : Nat) :=
  if boundary p.unicode s i then
    compile s p.unicode p.names 1 p.body ⟨i,[]⟩ (fun y => some (some y))
  else some none

theorem eligible (yes : attempt s p i = some (some y)) :
    boundary p.unicode s i = true := by
  rw [attempt] at yes
  split at yes
  next ok => exact ok
  next => cases yes

theorem success (small : i ≤ s.length) (yes : attempt s p i = some (some y)) :
    i ≤ y.index ∧ y.Valid s := by
  have fresh : (State.mk i []).Valid s := ⟨small,fun _ _ m => by cases m⟩
  rw [attempt,ite_eq_left (eligible yes)] at yes
  obtain ⟨_,ok,le,done⟩ := compile_forward _ _ _ fresh _ _ yes
  cases done
  exact ⟨le,ok⟩

def walk (s : Text) (p : Rule) : Nat → Nat → Option (Option Hit)
  | i,n =>
    match attempt s p i with
    | none => none
    | some (some y) => some (some ⟨i,y⟩)
    | some none =>
      match n with
      | 0 => some none
      | k+1 => walk s p (i+1) k

inductive Tried (s : Text) (p : Rule) : Nat → Nat → Option Hit → Prop where
  | found : attempt s p i = some (some y) → Tried s p i n (some ⟨i,y⟩)
  | last : attempt s p i = some none → Tried s p i 0 none
  | next : attempt s p i = some none → Tried s p (i+1) n r → Tried s p i (n+1) r

theorem walk_iff : walk s p i n = some r ↔ Tried s p i n r := by
  constructor
  · induction n generalizing i with
    | zero =>
      rw [walk]
      cases eq : attempt s p i with
      | none => intro no;cases no
      | some y =>
        cases y with
        | none => intro ok;cases ok;exact .last eq
        | some a => intro ok;cases ok;exact .found eq
    | succ n ih =>
      rw [walk]
      cases eq : attempt s p i with
      | none => intro no;cases no
      | some y =>
        cases y with
        | none => exact fun ok => .next eq (ih ok)
        | some a => intro ok;cases ok;exact .found eq
  · intro ok
    induction ok with
    | @found i y n hit => cases n <;> rw [walk,hit]
    | last no => rw [walk,no]
    | next no _ ih => rw [walk,no];exact ih

theorem Tried.bounds {a : Hit} (ok : Tried s p i n r) (total : i+n = s.length)
    (eq : r = some a) : i ≤ a.start ∧ a.whole.Valid s ∧ a.stop.Valid s := by
  induction ok with
  | @found i y n hit =>
    cases eq
    have bound : i ≤ s.length := total ▸ Nat.le_add_right i n
    obtain ⟨le,valid⟩ := success bound hit
    exact ⟨Nat.le_refl _,⟨le,valid.1⟩,valid⟩
  | last => cases eq
  | @next i n r miss tried ih =>
    have bound : i + 1 + n = s.length := by rw [Nat.add_right_comm];exact total
    obtain ⟨start,ok⟩ := ih bound eq
    exact ⟨Nat.le_trans (Nat.le_succ _) start,ok⟩

def find (s : Text) (p : Rule) := walk s p 0 s.length

def Selected (s : Text) (p : Rule) (r : Option Hit) :=
  Tried s p 0 s.length r ∧ ∀ a, r = some a → a.whole.Valid s ∧ a.stop.Valid s

theorem find_iff : find s p = some r ↔ Selected s p r :=
  ⟨fun ok =>
    let done := walk_iff.mp ok
    ⟨done,fun _ eq => (done.bounds (Nat.zero_add _) eq).2⟩,fun done => walk_iff.mpr done.1⟩

theorem Selected.span (ok : Selected s p (some a)) (found : a.stop.slot i = some r) :
    r.Valid s ∧ (a.view s).stop.slot i = some (portion s r) := by
  refine ⟨(ok.2 _ rfl).2.span found,?_⟩
  rw [Hit.view,text_slot,found];rfl

end JsProof.Objects.RegExpMeasured
