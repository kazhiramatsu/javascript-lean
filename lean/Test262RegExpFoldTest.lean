import Test262RegExpFoldCreate

/-! A fresh receiver's test method converts the argument before
resolving exec. Accessor checks use the stored flags and the original
receiver independently of local modifier groups. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpFold
open Objects
open Values (Text Datum)
open RegExpCursor (Method)
open RegExpMatch (Lookup)
open RegExpSteps (ops)
open RegExpModifier (Query accessor)
open StringScripts (World State)
open StringFlags (Scope original)
open RegExpCore (AnswerId)
open Objects.RegExpFold (Rule)
open RegExpContext (inspectExec CheckedExec checked_exec)

def invoke (p : Rule) (i : ObjectId) (m : Method) (v : Datum) (h : World) := do
  if (m.lookup i).check h then
    let (.normal s,t) ← Strings.toText ops.strings h (.primitive v) | none
    if inspectExec i t m then Objects.RegExpFold.run ops p t i s else none
  else none

structure Invoked (p : Rule) (i : ObjectId) (m : Method) (v : Datum) (h : World)
    (result : Outcome State AnswerId) : Prop where
  lookup : (m.lookup i).Read h
  entered : ∃ s t, Strings.Coerced ops.strings h (.primitive v) .string ops.strings.codec.asText
    (.normal s,t) ∧ CheckedExec i t m ∧ Objects.RegExpFold.Executed ops p t i s result

theorem invoked (ok : invoke p i m v h = some result) : Invoked p i m v h result := by
  unfold invoke at ok
  split at ok
  next method =>
    obtain ⟨⟨converted,t⟩,coercion,done⟩ := Assign.bind_some_iff.mp ok
    cases converted with
    | typeError | throwValue => cases done
    | normal s =>
      dsimp only at done
      split at done
      next lookup =>
        exact ⟨Lookup.read method,s,t,Strings.coerce_iff.mp coercion,checked_exec lookup,
          Objects.RegExpFold.run_iff.mp done⟩
      next => cases done
  next => cases ok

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

end JsProof.Test262.RegExpFold
