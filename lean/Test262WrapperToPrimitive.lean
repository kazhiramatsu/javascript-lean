import Test262WrapperHooks

/-! GetMethod on @@toPrimitive precedes both ordinary candidates.
The second ordinary lookup uses the state returned by the first. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Wrappers
open Objects Conversion

abbrev exotic := Symbols.Constant.toPrimitive.id

def convert (h : World) (x : Subject) (hint : Option Hint) : Option Reply :=
  Exotic.run ops exotic (withBox h x) hint (.object h.nodes.length)

structure Converts (h : World) (x : Subject) (hint : Option Hint) (out : Reply) : Prop where
  allocation : Boxing.Executes (realm x) h .call (x.value h.nodes.length)
    ⟨.normal h.nodes.length,withBox h x,[.box (x.value h.nodes.length) (.normal h.nodes.length)]⟩
  conversion : Exotic.Converts ops exotic (withBox h x) hint (.object h.nodes.length) out

theorem converts_iff : convert h x hint = some out ↔ Converts h x hint out :=
  ⟨fun yes => ⟨boxed h x,Exotic.run_iff.mp yes⟩,fun yes => Exotic.run_iff.mpr yes.conversion⟩

theorem deterministic (a : Converts h x hint out) (b : Converts h x hint other) : out = other :=
  a.conversion.unique b.conversion

theorem fallback {h : World} {x : Subject} (hint : Option Hint)
    (got : read (withBox h x) h.nodes.length exoticKey = some (.normal method,u))
    (absent : Exotic.absent method = true) :
    convert h x hint = ordinary ops u h.nodes.length (hint.getD .number) := by
  change ops.get (withBox h x) h.nodes.length (.symbol exotic) = _ at got
  rw [convert,Exotic.run,Exotic.fromObject,got]
  dsimp only [Option.bind,Outcome.bind]
  rw [ite_eq_left absent]

theorem default_and_number {h : World} {x : Subject}
    (got : read (withBox h x) h.nodes.length exoticKey = some (.normal method,u))
    (absent : Exotic.absent method = true) :
    convert h x none = convert h x (some .number) :=
  (fallback _ got absent).trans (fallback _ got absent).symm

theorem ordinary_path {h : World} {x : Subject} {hint : Option Hint}
    (got : read (withBox h x) h.nodes.length exoticKey = some (.normal method,u))
    (absent : Exotic.absent method = true) (ran : Converts h x hint (.normal v,t)) :
    Attempts ops u h.nodes.length (hint.getD .number).first (.normal (some v),t) ∨
    ∃ next, Attempts ops u h.nodes.length (hint.getD .number).first (.normal none,next) ∧
      Attempts ops next h.nodes.length (hint.getD .number).second (.normal (some v),t) := by
  have eq := converts_iff.mpr ran
  rw [fallback hint got absent] at eq
  exact (ordinary_iff.mp eq).accepted

theorem abrupt_first {h : World} {x : Subject} {hint : Option Hint}
    (got : read (withBox h x) h.nodes.length exoticKey = some (.normal method,u))
    (absent : Exotic.absent method = true)
    (first : Attempts ops u h.nodes.length (hint.getD .number).first (.throwValue e,t)) :
    convert h x hint = some (.throwValue e,t) := by
  rw [fallback hint got absent]
  exact (Ordinary.thrown first).run

theorem exhausted_methods {h : World} {x : Subject} {hint : Option Hint}
    (got : read (withBox h x) h.nodes.length exoticKey = some (.normal method,u))
    (absent : Exotic.absent method = true)
    (first : Attempts ops u h.nodes.length (hint.getD .number).first (.normal none,v))
    (second : Attempts ops v h.nodes.length (hint.getD .number).second (.normal none,t)) :
    convert h x hint = some (.typeError,t) := by
  rw [fallback hint got absent]
  exact exhausted first second

end JsProof.Test262.Wrappers
