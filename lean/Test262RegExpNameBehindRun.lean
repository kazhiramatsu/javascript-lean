import Test262RegExpNameBehindObserve

/-! Independent comparisons of fresh literals. The only shared state
is the unchanged standard library. All reachable result objects are
local to each assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpNameBehind
open Objects
open RegExpDirections (Term)
open RegExpDirectionNames (Rule)
open RegExpNames (Names)
open Values (Text Datum)
open StringScripts (World)

inductive Expect where
  | array (keys : Bool) (items : List Datum)
  | access (sel : Selection)
  deriving Lean.ToExpr, Repr

structure Row where
  pattern : Literal
  input : Text
  expected : Expect
  deriving Lean.ToExpr, Repr

def initial (keys : Bool) :=
  if keys then RegExpResultProbe.initial else StringPattern.initial

def assess (p : Literal) (s : Text) : Expect → Option World
  | .array keys xs => arrays p s keys xs (initial keys)
  | .access sel => do
    let (v,t) ← call p s StringPattern.initial .matching
    guard (examine t v sel)
    return t

inductive Assessed (p : Literal) (s : Text) : Expect → World → Prop where
  | array : ComparedArrays p s keys xs (initial keys) t → Assessed p s (.array keys xs) t
  | access : Called p s StringPattern.initial .matching v t → Examined t v sel →
      Assessed p s (.access sel) t

theorem assessed (ok : assess p s e = some t) : Assessed p s e t := by
  cases e with
  | array => exact .array (compared ok)
  | access =>
    obtain ⟨⟨v,u⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,test,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact .access (called hit) (examined (GeneratorMeta.guarded test))

def run (r : Row) : Option World := do
  guard (Strings.allowed r.input)
  assess r.pattern r.input r.expected

def Ran (r : Row) (t : World) :=
  Text.Representable r.input ∧ Assessed r.pattern r.input r.expected t

theorem ran (ok : run r = some t) : Ran r t := by
  obtain ⟨_,valid,rest⟩ := Assign.bind_some_iff.mp ok
  exact ⟨Strings.allowed_iff.mp (GeneratorMeta.guarded valid),assessed rest⟩

abbrev Program := List Row

def every (rs : Program) := rs.all (fun r => (run r).isSome)

def check (p : Program) := !p.isEmpty && every p

inductive All : Program → Prop where
  | empty : All []
  | step : Ran r t → All rs → All (r::rs)

def Verified (p : Program) := p ≠ [] ∧ All p

theorem executed (ok : every xs = true) : All xs := by
  induction xs with
  | nil => exact .empty
  | cons x xs ih =>
    obtain ⟨yes,rest⟩ := Bool.and_eq_true_iff.mp ok
    cases hit : run x with
    | none => change (run x).isSome = true at yes;rw [hit] at yes;cases yes
    | some v => exact .step (ran hit) (ih rest)

theorem add (left : All xs) (right : All ys) : All (xs ++ ys) := by
  induction left with
  | empty => exact right
  | step h _ ih => exact .step h ih

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨more,steps⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨(fun empty => by cases empty;cases more),executed steps⟩

end JsProof.Test262.RegExpNameBehind
