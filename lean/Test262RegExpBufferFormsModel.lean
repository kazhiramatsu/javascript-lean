import ObjectRegExpBufferSyntax
import Test262RegExpTemplateFactory

/-! Under the buffer proposal every valid assertion has a matcher and
a fresh object. Standalone literals use the intrinsic. Constructor calls
resolve the global first. The earlier edition grammar fails before
evaluation at a literal, or in RegExpInitialize for a constructor. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000
namespace JsProof.Test262.RegExpBufferForms
open Objects RegExpBuffer
open Values (Text)
open Negative.RegExp (Permitted)
open StringScripts (World getter)
open RegExpTemplate (text initial path)
open RegExpConstructor (raw ready Initialized)
open RegExpMatch (resolve Resolved resolved)
open StringFlags (prototype)

structure Form where
  literal : Bool
  source : Text
  flags : Text
  deriving Lean.ToExpr, DecidableEq, Repr

def accepts (s f : Text) :=
  unicode f && (lone s).isSome && Strings.allowed s && Strings.allowed f

def factory := {RegExpTemplate.factory with accepts := accepts}

def world (tail : List Object) : World :=
  {initial with nodes := initial.nodes ++ tail}

def Form.valid (x : Form) := accepts x.source x.flags

def Form.Legacy (x : Form) :=
  ∃ a : Anchor, x.source = a.units ∧ Unicode x.flags ∧
    RegExpStrict.Violation ['\\',a.letter] (.legacy true .identityEscape) ∧
    ∀ strict, ¬Permitted strict (.legacy true .identityEscape)

structure Issued (x : Form) (h : World) (id : ObjectId) (t : World) : Prop where
  code : ∃ a, Compiled x.source x.flags a
  references : Resolved h (path x.literal)
  primitive : factory.strings.isRegExp h (text x.source) = some (.normal false,h)
  fresh : h.node id = none
  object : t.node id = some StringFlags.literal
  allocation : h.allocate StringFlags.literal = (id,t)
  complete : Initialized factory (h.allocate (raw prototype)).2 id (text x.source) x.flags
    (.normal (ready id x.source x.flags),t)

theorem stable (tail : List Object) (literal : Bool) :
    Resolved (world tail) (path literal) := by
  apply resolved
  cases literal <;> rfl

theorem issued {x : Form} (tail : List Object) (ok : x.valid = true) :
    x.Legacy ∧ Issued x (world tail) (world tail).nodes.length
      (world (tail ++ [StringFlags.literal])) := by
  obtain ⟨z,f⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨y,s⟩ := Bool.and_eq_true_iff.mp z
  obtain ⟨mode,key⟩ := Bool.and_eq_true_iff.mp y
  cases hit : lone x.source with
  | none => rw [hit] at key;cases key
  | some a =>
    let h := world tail
    refine ⟨⟨a,lone_iff.mp hit,unicode_sound mode,baseline a,no_identity a⟩,
      ⟨a,compiled mode hit⟩,stable tail _,rfl,h.allocate_fresh StringFlags.literal,
      h.node_allocate StringFlags.literal,rfl,?_⟩
    have first := Strings.coerce_iff.mp
      (Strings.MatchCreation.primitive s factory.strings (h.allocate (raw prototype)).2)
    have second := Strings.coerce_iff.mp
      (Strings.MatchCreation.primitive f factory.strings (h.allocate (raw prototype)).2)
    exact .normal (a := x.source) first (.normal second
      ⟨ok,.normal (RegExpConstructor.set_zero h prototype getter 2) rfl⟩)

abbrev Program := List Form

inductive Steps : World → Program → World → Prop where
  | stop : Steps h [] h
  | more : x.Legacy → Issued x h i u → Steps u xs t → Steps h (x :: xs) t

theorem all {p : Program} (tail : List Object) (ok : p.all Form.valid = true) :
    ∃ t, Steps (world tail) p t := by
  induction p generalizing tail with
  | nil => exact ⟨_,.stop⟩
  | cons x xs ih =>
    obtain ⟨first,more⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨legacy,seen⟩ := issued tail first
    obtain ⟨t,done⟩ := ih (tail ++ [StringFlags.literal]) more
    exact ⟨t,.more legacy seen done⟩

def check : Program → Bool
  | [] => false
  | x :: xs => (x :: xs).all Form.valid

inductive Failure : Program → Prop where
  | early : p.any Form.literal = true → (∃ x, x ∈ p ∧ x.literal = true ∧ x.Legacy) →
      Failure p
  | initialize : (x :: xs).any Form.literal = false → x.Legacy →
      Resolved initial (path false) → Failure (x :: xs)

theorem bad_literal {p : Program} {h t} (ok : Steps h p t) (found : p.any Form.literal = true) :
    ∃ x, x ∈ p ∧ x.literal = true ∧ x.Legacy := by
  induction ok with
  | stop => cases found
  | @more x h i u xs t bad _ _ ih =>
    cases first : x.literal with
    | true => exact ⟨x,.head _,first,bad⟩
    | false =>
      change (x.literal || xs.any Form.literal) = true at found
      rw [first,Bool.false_or] at found
      obtain ⟨y,member,yes,no⟩ := ih found
      exact ⟨y,.tail _ member,yes,no⟩

theorem baseline_failure {x xs t} (ok : Steps initial (x :: xs) t) : Failure (x :: xs) := by
  cases lit : (x :: xs).any Form.literal with
  | false =>
    cases ok with
    | more bad _ _ => exact .initialize lit bad (stable [] false)
  | true => exact .early lit (bad_literal ok lit)

def Verified (p : Program) := (∃ t, Steps initial p t) ∧ Failure p

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  cases p with
  | nil => cases ok
  | cons x xs =>
    have steps : ∃ t, Steps initial (x :: xs) t := all [] ok
    obtain ⟨t,run⟩ := steps
    exact ⟨⟨t,run⟩,baseline_failure run⟩

end JsProof.Test262.RegExpBufferForms
