import ObjectRegExpTrackMatcher

/-! The non-global, non-sticky RegExpBuiltinExec search checks
every position through the end of the input in UTF-16 units. A
successful trial supplies both the old text cursor and the spans.
Reject unsupported matcher states without skipping the candidate. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpTracks
open Values (Text)
open RegExpNames (Names)
open RegExpIndices (Span)

structure Hit where
  start : Nat
  stop : State
  deriving Lean.ToExpr, Repr, DecidableEq

def Hit.view (a : Hit) (s : Text) : RegExpCore.Hit :=
  ⟨RegExpCore.initial a.start (s.drop a.start),a.stop.cursor s⟩

def Hit.whole (a : Hit) : Span := ⟨a.start,a.stop.index⟩

def attempt (s : Text) (p : Term) (i : Nat) :=
  compile s p.names 1 p ⟨i,[]⟩ (fun y => some (some y))

theorem success (small : i ≤ s.length) (yes : attempt s p i = some (some y)) :
    i ≤ y.index ∧ y.Valid s := by
  have fresh : (State.mk i []).Valid s := ⟨small,fun _ _ m => by cases m⟩
  unfold attempt at yes
  obtain ⟨_,ok,le,done⟩ := compile_forward _ _ _ fresh _ _ yes
  cases done
  exact ⟨le,ok⟩

def walk (s : Text) (p : Term) : Nat → Nat → Option (Option Hit)
  | i,n =>
    match attempt s p i with
    | none => none
    | some (some y) => some (some ⟨i,y⟩)
    | some none =>
      match n with
      | 0 => some none
      | k+1 => walk s p (i+1) k

inductive Tried (s : Text) (p : Term) : Nat → Nat → Option Hit → Prop where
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

def find (s : Text) (p : Term) := walk s p 0 s.length

def Selected (s : Text) (p : Term) (r : Option Hit) :=
  Tried s p 0 s.length r ∧ ∀ a, r = some a → a.whole.Valid s ∧ a.stop.Valid s

theorem find_iff : find s p = some r ↔ Selected s p r :=
  ⟨fun ok =>
    let done := walk_iff.mp ok
    ⟨done,fun _ eq => (done.bounds (Nat.zero_add _) eq).2⟩,fun done => walk_iff.mpr done.1⟩

theorem Selected.span (ok : Selected s p (some a)) (found : a.stop.slot i = some r) :
    r.Valid s ∧ (a.view s).stop.slot i = some (portion s r) := by
  refine ⟨(ok.2 _ rfl).2.span found,?_⟩
  rw [Hit.view,text_slot,found];rfl

end JsProof.Objects.RegExpTracks
