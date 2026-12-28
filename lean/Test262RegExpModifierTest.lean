import Test262RegExpModifierCreate

/-! Local changes to i, m, s affect matching. Ordinary flag getter
calls use the original flags of the receiver. Consecutive test calls
start from the previous completion heap, including lastIndex. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpModifier
open Objects
open Values (Text)
open RegExpContext (Literal invoke Invoked invoked)
open StringScripts (World)
open StringFlags (Scope original)
open RegExpFlags (Flag)

inductive Query where
  | test (subject : Text) (expected : Bool)
  | property (flag : Flag) (expected : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

def accessor (f : Flag) : Found :=
  ⟨StringFlags.prototype,.accessor (some (StringFlags.reading f)) none false true⟩

def inspect (p : Literal) (i : ObjectId) (h : World) : Query → Option World
  | .test s expected => do
    let (.normal a,t) ← invoke p.rule i .test (.text s) h | none
    if a.isSome = expected then some t else none
  | .property f expected =>
    if search h i f.key 3 = some (some (accessor f)) ∧ p.flags.contains f.unit = expected
    then some h else none

inductive Observed (scope : Scope) (p : Literal) (i : ObjectId) (h : World) :
    Query → World → Prop where
  | test : Invoked p.rule i .test (.text s) h (.normal a,t) →
      a.isSome = b → Observed scope p i h (.test s b) t
  | property : Search h i f.key 3 (some (accessor f)) →
      p.flags.contains f.unit = b →
      Get (StringFlags.getter scope) h i f.key (.object i) 3 (.normal (.primitive (.flag b)),h) →
      Observed scope p i h (.property f b) h

variable {scope : Scope} {p : Literal} {h t : World}

theorem observed (brand : original scope i = some p.flags) (ok : inspect p i h q = some t) :
    Observed scope p i h q t := by
  cases q with
  | test s b =>
    obtain ⟨⟨result,u⟩,entered,done⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | throwValue | typeError => cases done
    | normal a =>
      change (if a.isSome = b then some u else none) = some t at done
      split at done
      next valid => cases done;exact .test (invoked entered) valid
      next => cases done
  | property f b =>
    rw [inspect] at ok
    split at ok
    next valid =>
      cases ok
      have found := search_iff.mpr valid.1
      refine .property found valid.2 ?_
      rw [← valid.2]
      exact StringFlags.flag brand f found
    next => cases ok

theorem unaffected {q : Literal} (same : p.flags = q.flags) (f : Flag) (b : Bool) (i : ObjectId) (h : World) :
    inspect p i h (.property f b) = inspect q i h (.property f b) := by
  rw [inspect,inspect,same]

theorem inherited (seen : Observed scope p i h (.property f b) t) :
    b = p.flags.contains f.unit ∧ t = h := by
  cases seen with
  | property _ flag => exact ⟨flag.symm,rfl⟩

def tests (p : Literal) (i : ObjectId) : World → List Query → Option World
  | h,[] => some h
  | h,q :: qs => do tests p i (← inspect p i h q) qs

inductive Tested (scope : Scope) (p : Literal) (i : ObjectId) :
    World → List Query → World → Prop where
  | done {h : World} : Tested scope p i h [] h
  | next {h t : World} : Observed scope p i h q t → Tested scope p i t qs u →
      Tested scope p i h (q :: qs) u

theorem tested (brand : original scope i = some p.flags) (ok : tests p i h qs = some t) :
    Tested scope p i h qs t := by
  induction qs generalizing h with
  | nil => cases ok;exact .done
  | cons q qs ih =>
    obtain ⟨u,head,tail⟩ := Assign.bind_some_iff.mp ok
    exact .next (observed brand head) (ih tail)

theorem test_append (first : tests p i h qs = some t) (tail : List Query) :
    tests p i h (qs ++ tail) = tests p i t tail := by
  induction qs generalizing h with
  | nil => cases first;rfl
  | cons q qs ih =>
    obtain ⟨u,head,done⟩ := Assign.bind_some_iff.mp first
    rw [List.cons_append,tests,head]
    exact ih done

end JsProof.Test262.RegExpModifier
