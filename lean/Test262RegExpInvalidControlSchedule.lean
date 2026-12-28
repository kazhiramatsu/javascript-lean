import Test262RegExpInvalidControlLoop

/-! The complete closed generator and its for-of consumer.
A literal used as a filter is compiled once in the decision procedure.
Every dynamic evaluation allocates its own branded object in Walk. -/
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

structure Range where
  lo : Nat
  hi : Nat
  deriving Repr, Lean.ToExpr

structure Program where
  before : List Range
  filter : Text
  range : Range
  body : Body
  deriving Repr, Lean.ToExpr

def test (a : Body) (q : Choice) (w : Range) :=
  decide (w.lo ≤ w.hi ∧ w.hi < 65536) && scan a q w.lo (w.hi + 1 - w.lo)

def plain (a : Body) : List Range → Bool
  | [] => true
  | w :: ws => test a none w && plain a ws

def check (x : Program) :=
  match compile x.filter with
  | none => false
  | some p =>
    decide (0 < x.body.divisor ∧ x.body.divisor ≤ 65536) &&
      plain x.body x.before && test x.body (some (x.filter,p)) x.range && row x.body none

inductive Plain (a : Body) : List Range → Realm → Realm → Prop where
  | done : Plain a [] r r
  | next : Walk a none w.hi w.lo r t → Plain a ws t u → Plain a (w :: ws) r u

def Completed (a : Body) (r : Realm) (u : Realm) :=
  ∃ t, Resumed a none r t ∧ Emitted t .undef true u

def Verified (x : Program) :=
  RegExpEscape.Installed ∧ (0 < x.body.divisor ∧ x.body.divisor ≤ 65536) ∧
    ∃ p r t u, compile x.filter = some p ∧
      Plain x.body x.before RegExpModifier.initial r ∧
      Walk x.body (some (x.filter,p)) x.range.hi x.range.lo r t ∧
      Completed x.body t u ∧ Frame u.heap

theorem ranged {a : Body} {r : Realm} (old : Frame r.heap)
    (d : 0 < a.divisor ∧ a.divisor ≤ 65536) (checked : Checked q)
    (ok : test a q w = true) : ∃ u, Walk a q w.hi w.lo r u ∧ Frame u.heap := by
  obtain ⟨limits,steps⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨order,small⟩ := of_decide_eq_true limits
  exact walked old d small checked (Nat.add_sub_of_le (Nat.le_succ_of_le order)) steps

theorem direct {a : Body} {r : Realm} (old : Frame r.heap)
    (d : 0 < a.divisor ∧ a.divisor ≤ 65536)
    (ok : plain a ws = true) : ∃ u, Plain a ws r u ∧ Frame u.heap := by
  induction ws generalizing r with
  | nil => exact ⟨r,.done,old⟩
  | cons w ws ih =>
    obtain ⟨go,next⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨t,step,more⟩ := ranged old d (q := none) trivial go
    obtain ⟨u,rest,last⟩ := ih more next
    exact ⟨u,.next step rest,last⟩

theorem verified (ok : check x = true) : Verified x := by
  unfold check at ok
  split at ok
  next => cases ok
  next p filter =>
    obtain ⟨first,body⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨before,keep⟩ := Bool.and_eq_true_iff.mp first
    obtain ⟨limit,unfiltered⟩ := Bool.and_eq_true_iff.mp before
    have d := of_decide_eq_true limit
    obtain ⟨r,ordinary,after⟩ := direct (r := RegExpModifier.initial) RegExpGlyph.start d unfiltered
    obtain ⟨t,step,more⟩ := ranged after d (q := some (x.filter,p)) filter keep
    obtain ⟨z,empty,final⟩ := resumed more d (v := none) (fun _ h => nomatch h) body
    obtain ⟨done,last⟩ := emitted final .undef true
    exact ⟨RegExpEscape.installed,d,p,r,t,_,filter,ordinary,step,⟨z,empty,done⟩,last⟩

end JsProof.Test262.RegExpInvalidControl
