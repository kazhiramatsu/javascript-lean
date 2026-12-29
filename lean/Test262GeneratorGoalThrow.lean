import Test262GeneratorGoalEarly
import Test262ErrorFamilyRealm
import Test262GeneratorEnter

/-!
The assertion checks the original SyntaxError constructor by
identity. Track the actual prototype link in a separate projection
of the same fresh realm. No assertion observes a stack or a message.
For a call inside a generator the exception escapes the first next
and closes the generator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorGoal
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorEnter (stage calls make)
open GeneratorControl (Flow)

def error := ErrorFamily.Family.syntaxError
def exception : Object := {prototype := some error.proto}
def thrown (h : Store) := h.allocate exception
def tag (h : Store) : Prop :=
  h.node error.proto = some error.prototypeObject

theorem start : tag ErrorFamily.initial := rfl

theorem kept {h} (ok : tag h) : tag (thrown h).2 :=
  Heap.allocate_preserves ok _

def Observed (h : Store) :=
  let x := thrown h
  Get calls x.2 x.1 (key "constructor") (.object x.1) 2 (.normal (.object error.ctor),x.2)

theorem observed {h} (ok : tag h) : Observed h := by
  refine ⟨some ⟨error.proto,.data (.object error.ctor) true false true⟩,?_,.data⟩
  exact .parent (Heap.node_allocate h exception) rfl rfl (.own (kept ok) rfl)

def signal (k : Family) (xs : List Text) (i : Site) (h : Store) : Option (V × Store) := do
  let .permitted _ (some cause) ← compile true k xs | none
  guard (decide (cause = i))
  return (.object (thrown h).1,(thrown h).2)

theorem signal_iff {k xs i h} :
    signal k xs i h = some (.object (thrown h).1,(thrown h).2) ↔ SyntaxError k xs i := by
  rw [← syntax_iff]
  unfold signal
  constructor
  · intro ok
    obtain ⟨s,hc,ok⟩ := unpack ok
    cases s with
    | denied => cases ok
    | permitted s site =>
      cases site with
      | none => cases ok
      | some cause =>
        obtain ⟨_,check,_⟩ := unpack ok
        have eq : cause = i := of_decide_eq_true (guarded check)
        exact ⟨_,eq ▸ hc⟩
  · rintro ⟨s,ok⟩
    rw [ok]
    change (do guard (decide (i = i)); return (.object (thrown h).1,(thrown h).2) :
        Option (V × Store)) = _
    rw [decide_eq_true rfl]
    rfl

def run (xs : List Text) (h : Store) (_ : Unit) :=
  signal .generator xs .combined h

def evaluation : Flow Unit := .perform () fun e => .stop (.thrown e)

def Enters (xs : List Text) (h : Store) :=
  let t := stage h
  let x := thrown t.h
  Get calls t.h t.receiver (key "next") (.object t.receiver) 3
    (.normal (.object t.nextFn),t.h) ∧
  Generator.Resumed (GeneratorPause.ops (run xs) make .undef t.receiver)
    ⟨.start evaluation,t.h⟩ () (.object t.receiver)
    (.throwValue (.object x.1),⟨.closed,x.2⟩) ∧
  Observed t.h

theorem enters {xs h} (ok : SyntaxError .generator xs .combined) (installed : tag h) :
    Enters xs h := by
  refine ⟨GeneratorEnter.accessed h calls,?_,observed (GeneratorEnter.preserved installed)⟩
  apply (GeneratorPause.resumed_iff _).mpr
  have step : run xs (stage h).h () =
      some (.object (thrown (stage h).h).1,(thrown (stage h).h).2) := signal_iff.mpr ok
  exact ⟨_,GeneratorControl.Trace.step step .stop,rfl⟩

end JsProof.Test262.GeneratorGoal
