import Test262TryWithObject

/-!
A successful catch validates the payload before a possible write. An optional normal cleanup writes p2 while retaining the previous completion. The change relation exposes every intermediate heap and comparison. A failed comparison never becomes a successful throw observation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryWith
open JsProof.Values (Text)
open GeneratorMeta (unpack repack)
open ThrowAlias (World str invoke field)

inductive Payload where
  | literal (x : Text)
  | reference (name : String)
  deriving Lean.ToExpr

def Payload.get (s : World) : Payload → Option (V × World)
  | .literal x => some (str x,s)
  | .reference n => retrieve n s

def change (x : String) (v : Option Text) (s : World) :=
  match v with
  | none => some s
  | some next => store x (str next) s

structure Trial where
  before : Option Text
  payload : Payload
  expected : Text
  after : Option Text
  cleanup : Option Text
  deriving Lean.ToExpr

def Trial.body (p : Trial) : Action := fun s => do
  let t ← change "p1" p.before s
  let (v,w) ← p.payload.get t
  pure (.thrown v,w)

def Trial.handler (p : Trial) : Handler := fun thrown s => do
  guard (decide (thrown = str p.expected))
  let t ← change "p1" p.after s
  pure (.normal (p.after.map str),t)

def put (name : String) (v : Text) : Action := fun s => do
  let t ← store name (str v) s
  pure (.normal (some (str v)),t)

def Trial.finish (p : Trial) : Option Action := p.cleanup.map (put "p2")

def Trial.run (p : Trial) (s : World) : Option World := do
  let (.normal _,t) ← TryFlow.run .undef p.body (some p.handler) p.finish s | none
  pure t

def Trial.Flow (p : Trial) (s t : World) : Prop :=
  ∃ slot, TryFlow.Execution .undef p.body (some p.handler) p.finish s (.normal slot,t)

def Trial.Changes (p : Trial) (s t : World) : Prop :=
  ∃ a b c, change "p1" p.before s = some a ∧
    p.payload.get a = some (str p.expected,b) ∧
    change "p1" p.after b = some c ∧ change "p2" p.cleanup c = some t

theorem run_iff {p : Trial} {s t} : p.run s = some t ↔ p.Flow s t := by
  constructor
  · intro hit
    obtain ⟨⟨status,u⟩,ran,hit⟩ := unpack hit
    cases status with
    | normal => cases hit;exact ⟨_,TryFlow.run_iff.mp ran⟩
    | _ => cases hit
  · rintro ⟨_,flow⟩
    exact repack (TryFlow.run_iff.mpr flow) rfl

theorem body_iff {p : Trial} {s u v} :
    p.body s = some (.thrown v,u) ↔ ∃ a,change "p1" p.before s = some a ∧
      p.payload.get a = some (v,u) := by
  constructor
  · intro hit
    obtain ⟨a,ran,hit⟩ := unpack hit
    obtain ⟨⟨_,_⟩,got,hit⟩ := unpack hit
    cases hit;exact ⟨a,ran,got⟩
  · rintro ⟨_,hit,got⟩
    exact repack hit (repack got rfl)

theorem cleaned {p : Trial} {r u : TryFlow.Outcome World V}
    (done : TryFlow.Cleaned .undef p.finish r u) :
    change "p2" p.cleanup r.2 = some u.2 := by
  unfold Trial.finish at done
  cases last : p.cleanup with
  | none => rw [last] at done;cases done;rfl
  | some next =>
    rw [last] at done
    cases done with
    | normal ran _ =>
      obtain ⟨t,stored,ran⟩ := unpack ran
      cases ran
      exact stored
    | abrupt ran bad =>
      obtain ⟨_,_,ran⟩ := unpack ran
      cases ran;cases bad

theorem changes_iff {p : Trial} {s t} : p.Flow s t ↔ p.Changes s t := by
  constructor
  · rintro ⟨_,⟨⟨_,w⟩,⟨_,_⟩,ran,handled,done⟩⟩
    obtain ⟨a,changed,ran⟩ := unpack ran
    obtain ⟨⟨v,b⟩,got,ran⟩ := unpack ran
    cases ran
    cases handled with
    | bypass no => cases no
    | caught fault hit =>
      cases fault
      obtain ⟨_,same,hit⟩ := unpack hit
      cases of_decide_eq_true (GeneratorMeta.guarded same)
      obtain ⟨c,wrote,hit⟩ := unpack hit
      cases hit
      exact ⟨a,_,_,changed,got,wrote,cleaned done⟩
  · rintro ⟨a,b,c,changed,got,wrote,cleaned⟩
    have ran := (body_iff (p := p)).mpr ⟨a,changed,got⟩
    have hit : p.handler (str p.expected) b = some (.normal (p.after.map str),c) :=
      repack (x := ()) (by unfold guard;rw [decide_eq_true (Eq.refl (str p.expected))];rfl)
        (repack wrote rfl)
    unfold Trial.Flow Trial.finish
    cases last : p.cleanup with
    | none =>
      rw [last] at cleaned
      cases cleaned
      cases lastWrite : p.after <;> rw [lastWrite] at hit <;>
        exact ⟨_,TryFlow.caught (u := .undef) ran hit⟩
    | some x =>
      rw [last] at cleaned
      have finish : put "p2" x c = some (.normal (some (str x)),t) := repack cleaned rfl
      cases lastWrite : p.after <;> rw [lastWrite] at hit <;>
        exact ⟨_,TryFlow.normal_keeps (u := .undef) ran (.caught rfl hit) finish⟩

end JsProof.Test262.TryWith
