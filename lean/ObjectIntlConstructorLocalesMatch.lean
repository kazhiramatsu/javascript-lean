import ObjectIntlConstructorLocalesInput
import ObjectIntlConstruction
import ObjectIntlResolved

/-!
ECMA-402 ResolveLocale on small lists without subtags or extensions.
Only the listed languages have to be supported. Best fit is opaque off
these lists, including on a singleton unknown language. The default
is shared within the same realm and is otherwise unconstrained.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.ConstructorLocales
open Values (Text)
open Options (ascii)
open Canonical (Tags)
open Filter (Choice Memory calls matcher method noArguments)
open Options.Record (result localeKey)
open Locales (text)

inductive Family where
  | duration | list | relative | segmenter
  deriving DecidableEq, Lean.ToExpr, Repr

def Family.service : Family → Service
  | .duration => .duration
  | .list => .list
  | .relative => .relative
  | .segmenter => .segmenter

def Family.choices : Family → List Choice
  | .duration | .list => [.lookup,.fit]
  | .relative | .segmenter => [.fit,.lookup]

def Family.supported (f : Family) (name : Text) : Bool :=
  Canonical.admitted name (["de","en"].map ascii) ||
  (f == .segmenter && Canonical.admitted name (["sr","fr","ar"].map ascii))

def first (f : Family) : Tags → Option Text
  | [] => none
  | x::xs => if f.supported x then some x else first f xs

def observed (f : Family) (tags : Tags) :=
  decide (tags = [] ∨ tags = [ascii "en"] ∨ tags = [ascii "de"] ∨
    (f = .segmenter ∧ (tags = [ascii "sr"] ∨ tags = [ascii "fr",ascii "ar"] ∨
    tags = [ascii "xyz",ascii "ar"])))

structure Data where
  home : Text
  select : Text → Tags → Option Text

def Matches (f : Family) (d : Data) :=
  ∀ c : Choice, ∀ tags, observed f tags = true → d.select c.name tags = first f tags

def answer (d : Data) (c : Choice) (names : Tags) :=
  (d.select c.name names).getD d.home

theorem consistent (f : Family) (home : Text) :
    Matches f ⟨home,fun _ => first f⟩ := fun _ _ _ => rfl

structure Matcher (c : Choice) (h : Memory) : Prop where
  ready : LocaleEntry.prepare (Filter.ops .plain) (c.caller h) (c.input h) =
    some (.normal h.nodes.length,c.ready h)
  property : Get (calls .plain) (c.ready h) h.nodes.length matcher (.object h.nodes.length)
    3 (.normal c.property,c.ready h)
  choice : method c.property = some c.name

theorem uses (c : Choice) (h : Memory) : Matcher c h :=
  ⟨c.prepared h,c.read h,c.chosen⟩

def current (f : Family) (h : Memory) (i : ObjectId) (locale : Text) :=
  let slots := register (fun _ _ => false) i f.service
  enter slots f.service.name (.object i) [] h fun _ _ t =>
    let (j,u) := t.allocate (result locale [])
    some (.normal j,u)

def Resolved (f : Family) (locale : Text) :=
  ∀ (h : Memory) i (obj : Object), h.node i = some obj →
    let j := h.nodes.length
    let t := (h.allocate (result locale [])).2
    current f h i locale = some (.normal j,t) ∧ h.node j = none ∧
    t.node j = some (result locale []) ∧
    ∀ call, Get call t j localeKey (.object j) 1 (.normal (text locale),t)

theorem exposed (f : Family) (locale : Text) : Resolved f locale := by
  intro h i obj _
  refine ⟨?_,h.allocate_fresh (result locale []),h.node_allocate (result locale []),fun call => ?_⟩
  · rw [current,Intl.accepts (initialized_here (fun _ _ => false) i f.service)]
    rfl
  · have own : (result locale []).own localeKey = some (.fresh (text locale)) :=
      Object.own_put _ _ _
    exact ⟨_,.own (h.node_allocate _) own,.data⟩

theorem defaulted {f : Family} {d} (ok : Matches f d) :
    Matcher .absent noArguments ∧ answer d .absent [] = d.home ∧ Resolved f d.home := by
  refine ⟨uses ..,?_,exposed f d.home⟩
  rw [answer,ok .absent _ (by cases f <;> rfl)]
  rfl

end JsProof.Objects.Intl.ConstructorLocales
