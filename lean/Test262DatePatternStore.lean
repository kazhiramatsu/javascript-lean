import Test262DateDisplayRealm
import ObjectDateArgumentValue
import Test262RegExpCursorRealm
import Test262Assert

/-!
The fresh Date and RegExp heaps are separate namespaces.
No references cross them. Only a primitive UTF-16 string does.
The original matcher is retained across invocations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.DatePattern
open Objects Objects.Dates DateDisplayRealm
open Values (Text)
open Display (Style)
open GeneratorMeta (V)
open RegExpCursor (Context invoke Invoked)

inductive Source where
  | zero
  | text (s : Text)
  deriving Lean.ToExpr

def Source.input : Source → V
  | .zero => .primitive (.number .posZero)
  | .text s => .primitive (.text s)

def rendered (m : Style) (zone : Option Text) (a : Source) : Option Text := do
  let .normal e ← Argument.primitive a.input | none
  Display.render m zone e

structure Shown (m : Style) (zone : Option Text) (a : Source) (w : Dates.World Unit)
    (s : Text) (i : ObjectId) (e : Epoch) (t : Dates.World Unit) : Prop where
  converted : Argument.Interpreted a.input (.normal e)
  created : DateRealm.Created realm w e i t
  inherited : Resolves t i m
  observed : Display.Steps m zone t (.object i) (.normal (.primitive (.text s)),t.heap)

theorem shown {w m zone a s} (pre : Ready w) (ok : rendered m zone a = some s) :
    ∃ i e t, Shown m zone a w s i e t ∧ Ready t := by
  unfold rendered at ok
  obtain ⟨c,hit,ok⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | normal e =>
    have source := Argument.primitive_iff.mp hit
    obtain ⟨i,t,made⟩ := DateRealm.create pre.base (Argument.valid source)
    have next := pre.keep made.extendsOld
    exact ⟨i,e,t,⟨source,made,next.resolves made.holds m,
      Display.sound (Display.present made.holds.slot ok)⟩,next⟩
  | _ => cases ok

inductive Expect where
  | matchResult (nonNull : Bool)
  | text (expected : Text)
  deriving Lean.ToExpr

def supplied (s : Text) : RegExpCursor.Evaluate := fun h => some (.primitive (.text s),h)

def asserted (nonNull : Bool) : V → Bool
  | .object _ => nonNull
  | .primitive .null => !nonNull
  | _ => false

def observe (rx : Context) (h : StringScripts.World) (s : Text) :
    Expect → Option StringScripts.World
  | .matchResult b => do
    let (.normal v,t) ← invoke rx .exec h (supplied s) | none
    guard (asserted b v)
    return t
  | .text x => if x = s then some h else none

inductive Observed (rx : Context) (h : StringScripts.World) (s : Text) :
    Expect → StringScripts.World → Prop where
  | exec : Invoked rx .exec h (supplied s) (.normal v,u) → asserted b v = true →
      Observed rx h s (.matchResult b) u
  | text : Harness.same (.text x) (.text s) = true → Observed rx h s (.text x) h

theorem observed {rx h s a u} (ok : observe rx h s a = some u) :
    Observed rx h s a u := by
  cases a with
  | text x =>
    rw [observe] at ok
    by_cases heq : x = s
    · rw [ite_eq_left heq] at ok
      cases ok
      exact .text ((Harness.same_iff _ _).mpr (congrArg Values.Datum.text heq))
    · rw [ite_eq_right heq] at ok
      cases ok
  | matchResult b =>
    rw [observe] at ok
    obtain ⟨⟨c,t⟩,ran,ok⟩ := Assign.bind_some_iff.mp ok
    cases c with
    | normal v =>
      change (do guard (asserted b v); pure t) = some u at ok
      obtain ⟨accepted,endState⟩ := DescriptorScripts.guard_then.mp ok
      have eq : t = u := Option.some.inj endState
      cases eq
      exact .exec (RegExpCursor.invoked ran) accepted
    | _ => cases ok

end JsProof.Test262.DatePattern
