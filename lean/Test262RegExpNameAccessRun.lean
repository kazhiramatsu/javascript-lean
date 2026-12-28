import Test262RegExpNameAccessExec
import Test262RegExpShadowObserve

/-! Each assertion constructs its own receiver while retaining the
world of all previous calls. A dot key is derived independently of
the capture name before reading the actual groups property. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpNameAccess
open Values (Text)
open Objects
open RegExpCursor (Method)
open RegExpMatch (Lookup)
open RegExpTemplate (Frame text initial)
open StringScripts (World)
open RegExpNameCreate (Source create Created created)
open RegExpNamePattern (compile)
open RegExpShadow (namedValue looked_up ValueRead)

inductive Query where
  | test
  | group (raw expected : Text)
  deriving Lean.ToExpr

structure Row where
  input : Source
  subject : Text
  query : Query
  deriving Lean.ToExpr

def checkMethod (x : Frame) (h : World) : Query → Bool
  | .test => (Method.test.lookup x.id).check h
  | .group .. => true

def checkResult (i : ObjectId) (t : World) : Query → Bool
  | .test => true
  | .group raw expected =>
    match RegExpIdentifier.decode false raw with
    | none => false
    | some k => namedValue t i (text expected) (.named (.string k))

def observe (x : Frame) (h : World) (s : Text) (q : Query) : Option World := do
  if checkMethod x h q then
    let (i,t) ← invoke x h s
    if checkResult i t q then return t
  none

inductive Observed (x : Frame) (h : World) (s : Text) : Query → World → Prop where
  | test : (Method.test.lookup x.id).Read h → Matched x h s i t →
      RegExpUnit.test (methods x) h (.object x.id) (text s) = some (.normal true,t) →
      Observed x h s .test t
  | group : Matched x h s i t → RegExpIdentifier.Denotes false raw k →
      ValueRead t i (text expected) (.named (.string k)) →
      Observed x h s (.group raw expected) t

theorem observed (ok : observe x h s q = some t) : Observed x h s q t := by
  unfold observe at ok
  split at ok
  next selected =>
    obtain ⟨⟨i,u⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
    dsimp only at rest
    split at rest
    next same =>
      cases rest
      have seen := matched hit
      cases q with
      | test => exact .test (Lookup.read selected) seen seen.test
      | group raw =>
        rw [checkResult] at same
        split at same
        next => cases same
        next key eq => exact .group seen (RegExpIdentifier.decode_iff.mp eq) (looked_up same)
    next => cases rest
  next => cases ok

abbrev Program := List Row

def execute : Program → World → Option World
  | [],h => some h
  | row :: rows,h => do
    let (x,u) ← create compile row.input h
    execute rows (← observe x u row.subject row.query)

inductive Executed : Program → World → World → Prop where
  | nil : Executed [] h h
  | cons : Created compile row.input h x u → Observed x u row.subject row.query v →
      Executed rows v t → Executed (row :: rows) h t

theorem executed (ok : execute rows h = some t) : Executed rows h t := by
  induction rows generalizing h with
  | nil => cases ok;exact .nil
  | cons row rows ih =>
    rw [execute] at ok
    obtain ⟨⟨x,u⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨v,seen,last⟩ := Assign.bind_some_iff.mp rest
    exact .cons (created made) (observed seen) (ih last)

def check (p : Program) := (execute p initial).isSome
def Verified (p : Program) := ∃ t, Executed p initial t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : execute p initial with
  | none => rw [hit] at ok;cases ok
  | some t => exact ⟨t,executed hit⟩

end JsProof.Test262.RegExpNameAccess
