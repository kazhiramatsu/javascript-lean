import Test262DateClockDifference
import Test262DateCallTypeRead
import Test262DateDisplayRealm
import Test262DateInstance

/-! The function call and the construction each consume a separate
reading. Construct a fresh Date per row. Equal strings short-circuit
before either Date.parse call. Unequal strings go through a numeric
subtraction followed by Math.abs and a binary64 comparison. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DateClockPair
open Objects Objects.Dates
open GeneratorMeta (key)
open DateDisplayRealm (realm)
open Values (Number Text)

def math := DateJSONRealm.put {prototype := some 7} "abs" 26

def start := (DateDisplayRealm.initial.push math none).push DateHintRealm.fn none

def callable (i : ObjectId) := realm.calls i || i == 26

structure State (w : World Unit) : Prop where
  dates : DateDisplayRealm.Ready w
  abs : TemporalBuiltin.ValueSlot w.heap 25 "abs" 26

theorem initial : State start :=
  ⟨DateDisplayRealm.ready.keep (World.append (World.pushed _ _ _).2.2.2 (World.pushed _ _ _).2.2.2),
    ⟨math,rfl,Object.own_put ..⟩⟩

theorem State.keep {w t} (s : State w) (ext : w.extendsHeap t) : State t :=
  ⟨s.dates.keep ext,DateRealm.keeps ext s.abs⟩

structure Frame (host : English.Host) where
  first : Sample host
  second : Sample host

abbrev Timely (f : Frame h) := Window f.first.now f.second.now

def format (host : English.Host) (now : CallNow.Reading) : Text :=
  (Display.render .full (host.name now.milliseconds) (.finite now.milliseconds)).getD []

structure Parsed (w : World Unit) (a : Sample host) : Prop where
  resolved : IntrinsicOwn.Reads w.heap 0 (key "parse") (.object 23)
  invoked : realm.calls 23 = true
  english : English.Parsed (English.classify a.text) a.text (stamp a.now)
  actual : host.native a.text = .ofInt (stamp a.now)

theorem parsed (law : English.Agrees host) (s : State w) (a : Sample host) : Parsed w a :=
  ⟨IntrinsicOwn.HasSlot.read s.dates.parse,rfl,English.parse_iff.mp a.decoded,a.native law⟩

inductive Compared (w : World Unit) (f : Frame host) : Bool → Prop where
  | same : f.first.text = f.second.text → Compared w f true
  | difference : f.first.text ≠ f.second.text →
      IntrinsicOwn.Reads w.heap 25 (key "abs") (.object 26) →
      callable 26 = true →
      Parsed w f.first → Parsed w f.second →
      Arithmetic (host.native f.first.text) (host.native f.second.text)
        (stamp f.first.now) (stamp f.second.now) result → Compared w f result

theorem deterministic {f : Frame h} (one : Compared w f p) (two : Compared t f q) : p = q := by
  cases one with
  | same eq =>
    cases two with
    | same => rfl
    | difference ne => exact False.elim (ne eq)
  | difference ne _ _ _ _ a =>
    cases two with
    | same eq => exact False.elim (ne eq)
    | difference _ _ _ _ _ b => exact Option.some.inj (a.unique.symm.trans b.unique)

theorem compares (law : English.Agrees host) (s : State w) {f : Frame host}
    (bound : Timely f) : Compared w f true := by
  by_cases eq : f.first.text = f.second.text
  · exact .same eq
  have ok := window bound
  exact .difference eq (IntrinsicOwn.HasSlot.read s.abs) rfl
    (parsed law s _) (parsed law s _) (arithmetic law _ _ ok.1 ok.2)

structure Row where
  args : List DateCallType.Arg
  affirmative : Bool
  deriving Lean.ToExpr

abbrev Program := List Row

def check (p : Program) := !p.isEmpty && p.all Row.affirmative

inductive Observed (w : World Unit) (f : Frame host) (row : Row) :
    World Unit → Bool → Prop where
  | complete : DateCallType.ValuesOf row.args vs →
      realm.calls realm.ctor = true →
      CallNow.Steps (format host) f.first.now w vs
        (.normal (.primitive (.text f.first.text)),w) →
      DateRealm.Created realm w (.finite f.second.now.milliseconds) i t →
      DateDisplayRealm.Resolves t i .full →
      Display.Steps .full (host.name f.second.now.milliseconds) t (.object i)
        (.normal (.primitive (.text f.second.text)),t.heap) →
      Compared t f result → Observed w f row t result

theorem observed {f : Frame host} (s : State w) (row : Row) :
    ∃ t, State t ∧ ∀ b, Compared t f b → Observed w f row t b := by
  obtain ⟨_,vs⟩ := DateCallType.values row.args
  obtain ⟨_,t,made⟩ := DateRealm.create s.dates.base f.second.now.valid
  have post := s.keep made.extendsOld
  have txt : f.first.text = format host f.first.now := by
    rw [format,f.first.rendered];rfl
  exact ⟨t,post,fun _ test => .complete vs s.dates.base.instantiable
    (.current f.first.now.valid txt) made (post.dates.resolves made.holds _)
    (Display.sound (Display.present made.holds.slot f.second.rendered)) test⟩

inductive Runs (clock : Nat → Frame h) : Nat → World Unit → Program → Prop where
  | done : Runs clock n w []
  | step : Observed w (clock n) row t row.affirmative →
      Runs clock (n+1) t rest → Runs clock n w (row::rest)

theorem run (law : English.Agrees h) (clock : Nat → Frame h) (bound : ∀ n, Timely (clock n))
    {w} (s : State w) (n : Nat) {p} (ok : List.all p Row.affirmative = true) :
    Runs clock n w p := by
  induction p generalizing w n with
  | nil => exact .done
  | cons r rest ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨t,post,one⟩ := observed (f := clock n) s r
    refine .step (one _ ?_) (ih post (n+1) ok.2)
    rw [ok.1]
    exact compares law post (bound n)

end JsProof.Test262.DateClockPair
