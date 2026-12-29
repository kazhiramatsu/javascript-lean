import Test262AtomicPermitRead

/-!
The typed profile records each conversion before denial and preserves any caller-owned state, including all buffer bytes and waiter lists. The allowed control is continuation forwarding and makes no assertion about a positive timeout result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicPermit
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (unpack repack)
open Values (Text)
open AtomicAccess (Fault Request Read Location)
open AtomicWaitGate (Pending Record Resume Event Route Next Answer Layout Context Arg Call
  Probe Slot Declarations remember remembered)

def location (big : Bool) : Location := ⟨(layout big).fixed.record,0,0⟩

def history (big : Bool) : List Event :=
  [.convert .index,.convert (layout big).valueSlot,.convert .timeout]

def pending (big : Bool) := Pending.wait (location big) false 0 0

theorem reached (big : Bool) :
    (call big).route (layout big) .none = ⟨.pending (pending big),history big⟩ := by
  cases big <;> rfl

theorem denied_wait (big : Bool) :
    Stops false (layout big) .none (call big) (.raised .typeError) (history big) :=
  denied (reached big)

theorem passes_to_host (big : Bool) (mark : Record S) (later : Resume S) (s : S) :
    execute true (layout big) .none (call big) mark later s =
      later (pending big) ((history big).foldl mark s) := by
  rw [allowed,← Call.sound,reached]
  rfl

theorem only_denial (big flag : Bool) :
    Stops flag (layout big) .none (call big) (.raised .typeError) (history big) ↔
      flag = false := by
  constructor
  · intro ok
    cases flag with
    | false => rfl
    | true =>
      have run := ok Unit (fun s _ => s) (fun _ s => (.ok 0,s)) ()
      rw [passes_to_host] at run
      cases run
  · rintro rfl
    exact denied_wait big

theorem recorded (big : Bool) (later : Resume (List Event)) (prior : List Event) :
    execute false (layout big) .none (call big) remember later prior =
      (.error .typeError,prior ++ history big) := by
  rw [denied_wait big _ remember later prior,remembered]
  rfl

theorem state_preserved (big : Bool) (later : Resume S) (s : S) :
    execute false (layout big) .none (call big) (fun h _ => h) later s =
      (.error .typeError,s) := by
  rw [denied_wait big _ _ later s]
  rfl

theorem frame (big : Bool) (later : Resume (H × S)) (mark : Record S) (h : H) (s : S) :
    execute false (layout big) .none (call big) (fun t e => (t.1,mark t.2 e)) later (h,s) =
      (.error .typeError,h,(history big).foldl mark s) := by
  rw [denied_wait big _ _ later (h,s)]
  rfl

def run (_strict : Bool) (p : Program) : Option Nat := do
  guard (p.test.valid ⟨false,layout p.big,.none⟩)
  let .done actual := (restrict false ((call p.big).route (layout p.big) .none)).next | none
  guard (decide (actual = p.test.expected))
  pure 1

structure Runs (_strict : Bool) (p : Program) (n : Nat) : Prop where
  valid : p.test.valid ⟨false,layout p.big,.none⟩ = true
  entry : (call p.big).route (layout p.big) .none = ⟨.pending (pending p.big),history p.big⟩
  caught : Stops false (layout p.big) .none (call p.big) p.test.expected (history p.big)
  count : n = 1

theorem Runs.expected (ok : Runs strict p n) : p.expected = .typeError :=
  Answer.raised.inj (ok.caught.unique (denied_wait p.big)).1

theorem run_iff : run strict p = some n ↔ Runs strict p n := by
  constructor
  · intro ok
    obtain ⟨_,valid,ok⟩ := unpack ok
    rw [reached] at ok
    obtain ⟨_,answer,ok⟩ := unpack ok
    cases ok
    have eq : Answer.raised .typeError = p.test.expected :=
      of_decide_eq_true (GeneratorMeta.guarded answer)
    exact ⟨GeneratorMeta.guarded valid,reached _,eq ▸ denied_wait _ ,rfl⟩
  · intro ok
    have asserted := ok.expected
    rw [ok.count,run,ok.valid,reached]
    cases p with
    | mk big e => cases asserted; rfl

end JsProof.Test262.AtomicPermit
