import Test262RegExpCountValue

/-! The object can be allocated before or after the literal. A reset
function creates a fresh valueOf closure capturing its own argument.
Calls reuse the same RegExp object and the heap returned by the prior
call, resetting only the single tracked numeric counter. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCount
open Objects
open Values (Datum)
open StringScripts (World)
open RegExpCursor (Context create initial)

structure Item where
  value : Datum
  row : Row
  deriving Lean.ToExpr

def series (c : Context) (name : String) (clear : Bool) : World → List Item → Option World
  | h,[] => some h
  | h,x :: xs => do
    let (i,t) ← hold h name x.value
    let u ← step c t name i clear x.row
    series c name clear u xs

inductive Series (c : Context) (name : String) (clear : Bool) : World → List Item → World → Prop where
  | nil : Series c name clear h [] h
  | cons {x : Item} : hold h name x.value = some (i,t) → h.node i = none →
      Ran c t name i clear x.row u → Series c name clear u xs w →
      Series c name clear h (x :: xs) w

theorem fresh (ok : hold h name value = some (i,t)) : h.node i = none := by
  obtain ⟨_,_,_,_,empty,_⟩ := RegExpMatch.object_created ok
  exact empty

theorem series_checked (ok : series c name clear h xs = some w) :
    Series c name clear h xs w := by
  induction xs generalizing h with
  | nil => cases ok;exact .nil
  | cons x xs ih =>
    rw [series] at ok
    obtain ⟨⟨i,t⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨u,hit,done⟩ := Assign.bind_some_iff.mp rest
    exact .cons made (fresh made) (ran hit) (ih done)

inductive Calls where
  | named (x : Item)
  | inlineObject (x : Item)
  | resets (xs : List Item)
  deriving Lean.ToExpr

structure Program where
  count : String
  literal : RegExpSyntax.Literal
  calls : Calls
  deriving Lean.ToExpr

def run (name : String) (p : RegExpSyntax.Literal) : Calls → Option World
  | .named x => do
    let (i,t) ← hold (reset initial name) name x.value
    let (c,u) := create p t
    step c u name i false x.row
  | .inlineObject x =>
    let (c,h) := create p (reset initial name)
    series c name false h [x]
  | .resets xs =>
    let (c,h) := create p initial
    series c name true h xs

def Finished (name : String) (p : RegExpSyntax.Literal) (calls : Calls) (w : World) :=
  match calls with
  | .named x => ∃ i t, hold (reset initial name) name x.value = some (i,t) ∧
      (reset initial name).node i = none ∧
      let (c,u) := create p t
      Ran c u name i false x.row w
  | .inlineObject x =>
    let (c,h) := create p (reset initial name)
    Series c name false h [x] w
  | .resets xs =>
    let (c,h) := create p initial
    Series c name true h xs w

theorem finished (ok : run name p calls = some w) : Finished name p calls w := by
  cases calls with
  | named x =>
    rw [run] at ok
    obtain ⟨⟨i,t⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
    dsimp only at rest
    refine ⟨i,t,made,fresh made,?_⟩
    cases hit : create p t with
    | mk c u => rw [hit] at rest;exact ran rest
  | inlineObject x =>
    rw [run] at ok
    rw [Finished]
    cases hit : create p (reset initial name) with
    | mk c h => rw [hit] at ok;exact series_checked ok
  | resets xs =>
    rw [run] at ok
    rw [Finished]
    cases hit : create p initial with
    | mk c h => rw [hit] at ok;exact series_checked ok

def check (p : Program) := (run p.count p.literal p.calls).isSome

def Verified (p : Program) := ∃ w, Finished p.count p.literal p.calls w

theorem verified (ok : check p = true) : Verified p := by
  cases hit : run p.count p.literal p.calls with
  | none => rw [check,hit] at ok;cases ok
  | some w => exact ⟨w,finished hit⟩

end JsProof.Test262.RegExpCount
