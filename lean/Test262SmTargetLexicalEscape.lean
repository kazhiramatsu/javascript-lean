import Test262SmTargetLexicalBody

/-!
An escaped arrow is a fresh object. A base constructor explicitly returning it replaces the receiver. At yield the established suspension machine stores the continuation with an empty stack and returns an ordinary iterator result with done false. The next read uses the result object as receiver and still observes the lexical new.target.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetLexical
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)
open SmTargetCall (target same counter loopHead world proto current expected Rounds)
open CallTarget (Frame getNewTarget)

open SmTargetCall (Active step function cell)


def closure := GeneratorMeta.fn 1 "" 0
def save (h : Store) := (h.allocate closure).2
def deliver : FunctionNew.Base.Body Unit := fun _ h => some (.normal (.object h.nodes.length),save h)

def frame (strict construct : Bool) (h : Store) :=
  current strict construct [expected construct] h.nodes.length

def returned (strict construct : Bool) (h : Store) : Capture :=
  ⟨frame strict construct h,0,[],(step construct h).nodes.length⟩

theorem frame_exact (strict construct : Bool) (h : Store) :
    (frame strict construct h).args = [expected construct] ∧
    (frame strict construct h).value = expected construct :=
  let law := SmTargetCall.exact_target strict construct [expected construct] h.nodes.length
  ⟨law.2.1,law.2.2.1⟩

structure Returned (strict construct : Bool) (h t : Store) : Prop where
  made : (step construct h).node (returned strict construct h).arrowId = none
  identity : t.node (returned strict construct h).arrowId = some closure
  built : construct = true → FunctionNew.Base.Constructed deny deliver 0 function 1 h
    (.normal (.object (returned strict construct h).arrowId),t)
  lexical : ∀ later : Frame, (returned strict construct h).inside.read = some (expected construct) ∧
    getNewTarget [some later] = some later.value

theorem escaped_ok (strict construct : Bool) {h} (ready : Active h) :
    Returned strict construct h (save (step construct h)) := by
  refine ⟨(step construct h).allocate_fresh closure,(step construct h).node_allocate closure,?_,?_⟩
  · intro yes
    cases yes
    exact FunctionNew.Base.returned_object
      (body:=deliver) (u:=(h.allocate cell).2) (i:=h.nodes.length) ready.read rfl rfl
  · intro later
    exact ⟨(saved (returned strict construct h) later).1.trans (congrArg some (frame_exact strict construct h).2),rfl⟩

-- The generator stores the pending frame. After entering once and
-- checking the body probes, the next operation yields the closure.
def pending (formal : String) (strict : Bool) (i : Nat) : GeneratorMethod.Frame :=
  {code := [.pause], stack := [.object i], strict := strict, params := [formal],
    actual := [.undef],slots := Arguments.visible 0 [.undef]}

def frozen (formal : String) (strict : Bool) :=
  {pending formal strict 0 with code := [],stack := []}

def reply (i : Nat) : GeneratorMethod.Reply := ⟨.object i,false⟩
def sent (h : Store) := ((save h).allocate (reply h.nodes.length).object).2

structure Yielded (formal : String) (strict : Bool) (h t : Store) : Prop where
  stored : (save h).node h.nodes.length = some closure
  suspended : ∀ v, GeneratorMethod.Resumed {strict := strict} v
    (.suspendedStart (pending formal strict h.nodes.length))
    ⟨{strict := strict},.suspendedYield (frozen formal strict) [],.normal (reply h.nodes.length)⟩
  visible : Get deny t (save h).nodes.length (key "value") (.object (save h).nodes.length) 1
    (.normal (.object h.nodes.length),t)
  incomplete : (reply h.nodes.length).object.own (key "done") = some (.fresh (flag false))
  answer : (returned strict false h).inside.read = some .undef

theorem yielded (formal : String) (strict : Bool) (h : Store) : Yielded formal strict h (sent h) := by
  have visible := (save h).node_allocate (reply h.nodes.length).object
  exact ⟨h.node_allocate closure,fun _ => GeneratorMethod.resume_sound rfl,
    ⟨_,.own visible ((reply h.nodes.length).read .value),.data⟩,(reply h.nodes.length).read .done,
    captured _⟩

end JsProof.Test262.SmTargetLexical
