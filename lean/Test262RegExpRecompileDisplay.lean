import Test262RegExpRecompileRealm

/-! The two reads for RegExp.prototype.toString occur in source,
flags order. A display equality is proved simultaneously for every
EscapeRegExpPattern renderer on the two original slot strings.
No particular escaping convention is assumed. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpRecompile
open Objects
open Values (Text)
open StringFlags (prototype)
open RegExpFlags (Flag order canonical)
open RegExpDisplay (Original Render)
open RegExpConstructor (sourceKey)

def original (p : Parsed) : Original := ⟨p.source,p.flags⟩
def codes (q : Original) := canonical q.flags order
def scope (i : ObjectId) (q : Original) : StringFlags.Scope := {slots := [(i,q.flags)]}
def strings (m : Machine) : RegExpDisplay.Slots := fun i => (m.slots i).map original

def route (m : Machine) (i : ObjectId) (f : Flag) :=
  decide (search m.heap i f.key 3 = some (some (RegExpModifier.accessor f)))

theorem routed {m : Machine} {xs : List Flag} (ok : xs.all (route m i) = true) (hit : f ∈ xs) :
    Search m.heap i f.key 3 (some (RegExpModifier.accessor f)) := by
  induction xs with
  | nil => cases hit
  | cons x xs ih =>
    rw [List.all_cons] at ok
    cases hit with
    | head => exact search_iff.mpr (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1)
    | tail _ ne => exact ih (Bool.and_eq_true_iff.mp ok).2 ne

def ports (m : Machine) (i : ObjectId) :=
  decide (search m.heap i Strings.Protocol.flags 3 =
    some (some ⟨prototype,.accessor (some StringFlags.accessor) none false true⟩)) &&
  order.all (route m i)

def ReadsFlags (m : Machine) (i : ObjectId) (q : Original) :=
  RegExpFlags.Accessed (StringFlags.getter (scope i q)) StringFlags.accessor 3 m.heap i
    Strings.Protocol.flags (.normal (.primitive (.text (codes q))),m.heap)

theorem readsFlags (q : Original) (ok : ports m i = true) : ReadsFlags m i q := by
  obtain ⟨top,rest⟩ := Bool.and_eq_true_iff.mp ok
  have slot : StringFlags.original (scope i q) i = some q.flags := by
    unfold StringFlags.original scope
    dsimp only
    rw [List.find?_cons]
    dsimp only
    rw [show (i == i) = true from Nat.beq_refl i]
    rfl
  apply RegExpFlags.access_iff.mp
  exact StringFlags.flags slot (search_iff.mpr (of_decide_eq_true top))
    fun f => routed rest (by cases f <;> decide)

def ReadsSource (m : Machine) (i : ObjectId) (q : Original) :=
  ∀ render : Render, Get
    (RegExpDisplay.calls prototype RegExpSource.fn (strings m) render StringScripts.getter)
    m.heap i sourceKey (.object i) 3 (.normal (.primitive (.text (render q))),m.heap)

theorem readsSource {m : Machine} (slot : m.slots i = some p)
    (ok : RegExpSource.native m.heap i = true) : ReadsSource m i (original p) := by
  have h : strings m i = some (original p) := by rw [strings,slot];rfl
  exact fun render => RegExpDisplay.inherited h (RegExpSource.available ok) render _

inductive Projection where
  | source | flags | display
  deriving Lean.ToExpr

def Projection.value (render : Render) (p : Original) : Projection → Text
  | .source => render p
  | .flags => codes p
  | .display => 47 :: (render p ++ 47 :: codes p)

def observes (m : Machine) (i : ObjectId) : Projection → Bool
  | .source => RegExpSource.native m.heap i
  | .flags => ports m i
  | .display => (display i).check m.heap && RegExpSource.native m.heap i && ports m i

inductive Saw (m : Machine) (i : ObjectId) (q : Original) : Projection → Prop where
  | source : ReadsSource m i q → Saw m i q .source
  | flags : ReadsFlags m i q → Saw m i q .flags
  | display : (display i).Read m.heap → ReadsSource m i q → ReadsFlags m i q →
      Saw m i q .display

theorem saw {m : Machine} (slot : m.slots i = some p)
    (ok : observes m i k = true) : Saw m i (original p) k := by
  cases k with
  | source => exact .source (readsSource slot ok)
  | flags => exact .flags (readsFlags _ ok)
  | display =>
    obtain ⟨both,ports⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨seen,native⟩ := Bool.and_eq_true_iff.mp both
    exact .display (RegExpMatch.Lookup.read seen) (readsSource slot native) (readsFlags _ ports)

end JsProof.Test262.RegExpRecompile
