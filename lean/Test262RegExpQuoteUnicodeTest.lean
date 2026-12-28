import Test262RegExpQuoteUnicodeCompile

/-! Execute test on a Unicode literal through its inherited exec.
The receiver, UTF-16 return positions, heap and result are invariant
under admitted equivalent spellings. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpQuoteUnicode
open Objects
open Values (Text)
open RegExpCore (Code)
open RegExpQuotation (Same)
open RegExpSteps (ops)
open RegExpCursor (Context Method)
open StringScripts (World)
open StringMatchIterator (builtinExec)
open RegExpQuote (Row receiver)

section
variable {p q : Code} {i : ObjectId} {h : World} {s : Text}

def test (p : Code) (i : ObjectId) (h : World) (s : Text) :=
  let lib := RegExpUnicode.dispatch ops (Context.mk i p).slots builtinExec
  RegExpUnit.test lib h (.object i) (Strings.Composition.text s)

theorem reduced (p : Code) (valid : Text.Representable s)
    (read : (Method.exec.lookup i).Read h) :
    test p i h s = Outcome.after (RegExpUnicode.run .ecma2025 ops p h i s)
      fun answer t => some (.normal answer.isSome,t) := by
  let c := Context.mk i p
  have lookup : RegExpExec.Read (RegExpUnicode.dispatch ops c.slots builtinExec) h i RegExpExec.execKey
      (.normal (.object builtinExec),h) := read
  refine (RegExpUnicode.test_agrees valid c.branded lookup).trans ?_
  rw [RegExpUnicode.exec,c.branded,Strings.Composition.as_text valid]
  rfl

theorem identical (eq : Same p q) (valid : Text.Representable s)
    (read : (Method.exec.lookup i).Read h) : test p i h s = test q i h s := by
  rw [reduced p valid read,reduced q valid read,eq.unicode_execute]

def step (name : String) (p : Code) (i : ObjectId) (h : World) (r : Row) : Option World := do
  if (receiver name i).check h && (Method.test.lookup i).check h &&
      (Method.exec.lookup i).check h && Strings.allowed r.input then
    let (.normal b,t) ← test p i h r.input | none
    if b = r.expected then return t else none
  else none

structure Observed (name : String) (p : Code) (i : ObjectId) (h : World) (r : Row)
    (t : World) : Prop where
  variableRead : (receiver name i).Read h
  method : (Method.test.lookup i).Read h
  builtin : (Method.exec.lookup i).Read h
  tested : test p i h r.input = some (.normal r.expected,t)
  selected : ∃ answer, RegExpUnicode.Executed .ecma2025 ops p h i r.input (.normal answer,t) ∧
    answer.isSome = r.expected

theorem observed (ok : step name p i h r = some t) (same : Same p q) : Observed name q i h r t := by
  unfold step at ok
  split at ok
  next ready =>
    obtain ⟨paths,valid⟩ := Bool.and_eq_true_iff.mp ready
    obtain ⟨refs,read⟩ := Bool.and_eq_true_iff.mp paths
    obtain ⟨base,method⟩ := Bool.and_eq_true_iff.mp refs
    have exec := RegExpMatch.Lookup.read read
    obtain ⟨⟨reply,u⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
    rw [identical same (Strings.allowed_iff.mp valid) exec] at hit
    split at rest
    next b _ eq =>
      cases eq
      split at rest
      next expect =>
        subst b
        cases rest
        refine ⟨RegExpMatch.Lookup.read base,RegExpMatch.Lookup.read method,exec,hit,?_⟩
        rw [reduced _ (Strings.allowed_iff.mp valid) exec] at hit
        obtain ⟨⟨answer,z⟩,run,ok⟩ := Assign.bind_some_iff.mp hit
        cases answer with
        | normal a =>
          have eq : (Objects.Completion.normal a.isSome,z) = (.normal r.expected,t) := Option.some.inj ok
          obtain ⟨expected,rfl⟩ := Prod.mk.inj eq
          exact ⟨a,RegExpUnicode.run_iff.mp run,Objects.Completion.normal.inj expected⟩
        | _ => cases ok
      next => cases rest
    next => cases rest
  next => cases ok

end

def run (name : String) (p : Code) (i : ObjectId) : World → List Row → Option World
  | h,[] => some h
  | h,r::rs => do
    let t ← step name p i h r
    run name p i t rs

inductive Tests (name : String) (q : Code) (i : ObjectId) : World → List Row → World → Prop
  | done : Tests name q i h [] h
  | more : Observed name q i h r t → Tests name q i t rs u → Tests name q i h (r::rs) u

theorem tests (ok : run name p i h rows = some u) (same : Same p q) : Tests name q i h rows u := by
  induction rows generalizing h with
  | nil => cases ok;exact .done
  | cons r rs ih =>
    rw [run] at ok
    obtain ⟨_,here,more⟩ := Assign.bind_some_iff.mp ok
    exact .more (observed here same) (ih more)

end JsProof.Test262.RegExpQuoteUnicode
