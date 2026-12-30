import Test262RegExpForeignStaticDescriptor
import Test262Constructors
import Test262Methods
import ObjectRegExpEscapeInvoke

/-! Add the standard static escape method to each projected intrinsic
graph. The guest function is called with the home constructor as
receiver. The escape algorithm ignores that receiver. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpForeignStatic
open Objects
open RegExpPrototypeForeign
open StringScripts (World State)
open PrimitiveHome (key)
open IntrinsicOwn (Reads)
open Values (Text)

def escapeId : Side → ObjectId
  | .home => 62
  | .guest => 63

def fn (r : Side) : Object := ⟨some (r.atId 1),true,[]⟩

def install (h : World) (r : Side) : World :=
  let ctor := (h.node (r.atId 3)).getD {}
  h.setNode (r.atId 3) (ctor.put (key "escape") (BoxedBrand.link (escapeId r)))

def both : World :=
  let t := (start.allocate (fn .home)).2
  install (install (t.allocate (fn .guest)).2 .home) .guest

def extended (i : ObjectId) : Bool :=
  i == escapeId .home || i == escapeId .guest || callable i

def standard : Properties.Method := ⟨["RegExp"],"escape","escape",1⟩

structure Visible (r : Side) : Prop where
  declared : Constructors.Binds (Properties.standard "RegExp") ["RegExp","escape"] standard
  global : Reads both (r.atId 18) (key "RegExp") (.object (r.atId 3))
  method : Reads both (r.atId 3) (key "escape") (.object (escapeId r))
  slot : both.node (escapeId r) = some (fn r)
  call : ∀ call : Calls State, Get call both (escapeId r) (key "call")
    (.object (escapeId r)) 2 (.normal (.object (r.atId 2)),both)
  typeof : IntrinsicType.typeOf extended (.object (escapeId r)) = GeneratorMeta.str "function"

theorem visible (r : Side) : Visible r := by
  cases r <;> constructor
  all_goals first
    | exact Constructors.lookup_iff.mp rfl
    | rfl
    | intro call; exact get_iff.mpr rfl

def fits (s : Text) :=
  Strings.allowed s && decide ((RegExpEscape.escape s).length ≤ 9007199254740991)

def Escaped (s : Text) :=
  Visible .guest ∧ Visible .home ∧ escapeId .home ≠ escapeId .guest ∧
  ∃ y, RegExpEscape.Returned s y ∧
    ∀ receiver, RegExpEscape.invoke both receiver (.primitive (.text s)) =
      some (.normal y,both)

theorem escaped {s} (size : fits s = true) : Escaped s := by
  have run : ∀ receiver, RegExpEscape.invoke both receiver (.primitive (.text s)) =
      some (.normal (RegExpEscape.escape s),both) := by
    intro receiver
    rw [RegExpEscape.invoke]
    dsimp only
    unfold fits at size
    rw [ite_eq_left size]
  exact ⟨visible _,visible _,by decide,_,(RegExpEscape.invoke_iff.mp
    (run (.object (Side.home.atId 3)))).1,run⟩

inductive Program where
  | source (homeThrows guestThrows : Side)
  | escape (s ty : Text) (same : Bool)
  deriving Lean.ToExpr

def check : Program → Bool
  | .source a b => decide (a = .home ∧ b = .guest)
  | .escape s ty same =>
    fits s && decide (ty = GeneratorMeta.ascii "function" ∧ same = true)

def Verified : Program → Prop
  | .source a b => (a = .home ∧ b = .guest) ∧ Exchanged
  | .escape s ty same =>
    Escaped s ∧ ty = GeneratorMeta.ascii "function" ∧ same = true

theorem verified {p} (ok : check p = true) : Verified p := by
  cases p with
  | source => exact ⟨of_decide_eq_true ok,exchanged⟩
  | escape =>
    obtain ⟨fit,done⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨escaped fit,of_decide_eq_true done⟩

end JsProof.Test262.RegExpForeignStatic
