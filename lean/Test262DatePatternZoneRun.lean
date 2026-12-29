import Test262DatePatternMatch
import Test262DatePatternRun

/-!
The checker recognizes the actual suffix subexpression and proves
the preceding regexp against a host-independent UTC prefix. Its result
is sufficient for the original exec observations with every admissible
name, including a different name at each observed millisecond.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.DatePatternZone
open Objects Objects.Dates DateDisplayRealm
open Values (Text)
open Display (Style Fields spell)
open DatePattern (Row Source)
open ZonePattern (localClock)

abbrev Program := DatePattern.Program
abbrev Names := Int → Option Text

def finite (a : Source) : Option Int := do
  let .normal (.finite n) ← Argument.primitive a.input | none
  return n

def good (c : RegExpCore.Code) (a : Row) :=
  match a.expected with
  | .matchResult true => (finite a.source).any fun n =>
    (Display.fields n).any fun f =>
      localClock a.method && Strings.allowed (spell f none a.method) &&
      ZonePattern.supports c (spell f none a.method)
  | _ => false

def check (p : Program) := p.rows.all (good p.pattern.code)

def Policy (names : Names) (a : Row) :=
  ∀ n f, finite a.source = some n → Display.fields n = some f →
    ZonePattern.Name (names n) ∧ Text.Representable (spell f (names n) a.method)

def Admitted (names : Names) : List Row → Prop
  | [] => True
  | a::rows => Policy names a ∧ Admitted names rows

theorem absent {rows code} (ok : rows.all (good code) = true) :
    Admitted (fun _ => none) rows := by
  induction rows with
  | nil => trivial
  | cons a rest ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    refine ⟨?_,ih ok.2⟩
    intro n f found fields
    have first := ok.1
    rw [good,found] at first
    cases result : a.expected with
    | text => rw [result] at first;cases first
    | matchResult b =>
      rw [result] at first
      cases b with
      | false => cases first
      | true =>
        change (Display.fields n).any (fun f => localClock a.method &&
          Strings.allowed (spell f none a.method) &&
          ZonePattern.supports code (spell f none a.method)) = true at first
        rw [fields] at first
        exact ⟨trivial,Strings.allowed_iff.mp
          (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp first).1).2⟩

theorem converted {a n} (ok : finite a = some n) :
    Argument.primitive a.input = some (.normal (.finite n)) := by
  unfold finite at ok
  cases result : Argument.primitive a.input with
  | none => rw [result] at ok;cases ok
  | some c =>
    rw [result] at ok
    cases c with
    | normal e => cases e with
      | finite m => cases ok; rfl
      | invalid => cases ok
    | _ => cases ok

structure Computed (c : RegExpCore.Code) (names : Names) (a : Row) (n : Int) (s : Text) : Prop where
  epoch : finite a.source = some n
  observed : DatePattern.rendered a.method (names n) a.source = some s
  asserted : a.expected = .matchResult true
  valid : Text.Representable s
  matched : ZonePattern.Accepted c s

theorem computed {c names a} (host : Policy names a) (ok : good c a = true) :
    ∃ n s, Computed c names a n s := by
  unfold good at ok
  cases result : a.expected with
  | text => rw [result] at ok;cases ok
  | matchResult b =>
    rw [result] at ok
    cases b with
    | false => cases ok
    | true =>
      cases found : finite a.source with
      | none => rw [found] at ok;cases ok
      | some n =>
        rw [found] at ok
        change (Display.fields n).any (fun f => localClock a.method &&
          Strings.allowed (spell f none a.method) &&
          ZonePattern.supports c (spell f none a.method)) = true at ok
        cases fields : Display.fields n with
        | none => rw [fields] at ok;cases ok
        | some f =>
          rw [fields] at ok
          obtain ⟨tidy,legal⟩ := host n f found fields
          obtain ⟨both,first⟩ := Bool.and_eq_true_iff.mp ok
          have clock := (Bool.and_eq_true_iff.mp both).1
          refine ⟨n,_,found,?_,result,legal,ZonePattern.spelling clock first tidy⟩
          rw [DatePattern.rendered,converted found]
          change Display.render a.method (names n) (.finite n) = _
          rw [Display.render,fields]
          change (if Strings.allowed (spell f (names n) a.method) then
            some (spell f (names n) a.method) else none) = _
          rw [ite_eq_left (Strings.allowed_iff.mpr legal)]

inductive Runs (rx : RegExpCursor.Context) (names : Names) : Dates.World Unit →
    StringScripts.World → List Row → Dates.World Unit → StringScripts.World → Prop where
  | done : Runs rx names w h [] w h
  | step : Computed rx.code names a n s →
      DatePattern.Shown a.method (names n) a.source w s i e t →
      DatePattern.Observed rx h s a.expected u →
      Runs rx names t u rest v j → Runs rx names w h (a::rest) v j

theorem run {rx : RegExpCursor.Context} {names rows w h}
    (host : Admitted names rows) (dates : Ready w) (matcher : DatePatternMatch.Ready rx h)
    (ok : rows.all (good rx.code) = true) : ∃ v j, Runs rx names w h rows v j := by
  induction rows generalizing w h with
  | nil => exact ⟨_,_,.done⟩
  | cons a rest ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨_,_,hit⟩ := computed host.1 ok.1
    obtain ⟨_,_,_,display,dates⟩ := DatePattern.shown dates hit.observed
    obtain ⟨_,observed,live⟩ := DatePatternMatch.completed matcher hit.valid hit.matched
    obtain ⟨_,_,more⟩ := ih host.2 dates live ok.2
    rw [← hit.asserted] at observed
    exact ⟨_,_,.step hit display observed more⟩

def Completed (names : Names) (p : Program) :=
  let rx := (DatePattern.start p).1
  let h := (DatePattern.start p).2
  RegExpCursor.initial.node rx.id = none ∧ h.node rx.id = some StringFlags.literal ∧
  rx.code = p.pattern.code ∧ ∃ v j, Runs rx names initial h p.rows v j

theorem complete {names p} (host : Admitted names p.rows) (ok : check p = true) :
    Completed names p := by
  have alloc := RegExpCursor.allocated p.pattern RegExpCursor.initial
  exact ⟨alloc.1,alloc.2.1,alloc.2.2,run host ready (DatePatternMatch.ready _) ok⟩

def Verified (p : Program) := Completed (fun _ => none) p ∧
    ∀ names, Admitted names p.rows → Completed names p

theorem verified {p} (ok : check p = true) : Verified p :=
  ⟨complete (absent ok) ok,fun _ host => complete host ok⟩

end JsProof.Test262.DatePatternZone
