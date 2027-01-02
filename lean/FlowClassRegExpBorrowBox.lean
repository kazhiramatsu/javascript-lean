import FlowClassRegExpAccess
import Test262RegExpBorrow

/-! An ordinary receiver or hoisted function is allocated once. A
    primitive is wrapped only for lookup, preserving the actual call target. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpBorrow.BorrowFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch machine expectTrue Confirms)
open Values (Datum Text)
open StringScripts (World proto getter)
open StringScripts.StringFlow (Code V basic basic_effect object allocate fire fires)
open RegExpMatch.AccessFlow (path path_effect resolves assign assign_effect assigned)
open RegExpCursor (Method)

def receiver : Subject → Code V
  | .detached => .done .undef
  | .ordinary => object (proto 0)
  | .math => .done (.object RegExpOperand.mathId)
  | .hoisted => object (proto RegExpIterator.functionPrototype)
  | .boxed d => basic (.boxed (.datum d))
  | .primitive d => .done (.primitive d)

theorem receiver_effect (x) : effect (receiver x) initial = x.create := by
  cases x <;> try rfl
  rename_i d
  exact basic_effect (.boxed (.datum d)) initial

def baseId : V → Code ObjectId
  | .object i => .done i
  | .symbol _ => .blocked "symbol primitive outside this receiver table"
  | .primitive d =>
    fetch (StringScripts.wrapperPrototype (.primitive d)) fun _ =>
      (basic (.boxed (.datum d))).bind fun
        | .object i => .done i
        | _ => .blocked "expected an object wrapper"

theorem baseId_effect (v h) : effect (baseId v) h = box h v := by
  cases v with
  | primitive d =>
    rw [baseId,box]
    apply Flow.Linear.Query.Reads.visit
    intro _
    rw [sequence,basic_effect]
    cases StringScripts.simple (.boxed (.datum d)) h with
    | none => rfl
    | some pair => rcases pair with ⟨(_|_|_),_⟩ <;> rfl
  | _ => rfl

def publish (m : Method) : Option ObjectId → Code Unit
  | none => .done ()
  | some i => assign i m.target.1 (.object m.target.2)

theorem publish_iff {m holder h t} :
    Runs machine (publish m holder) h () t ↔ Installed m h holder t := by
  cases holder with
  | none =>
    exact ⟨fun seen => by cases seen; rfl,fun eq => by cases eq; exact .done⟩
  | some i =>
    exact (Flow.Linear.Commands.exact_run (assign_effect i m.target.1 (.object m.target.2) h)).trans
      assigned

end JsProof.Test262.RegExpBorrow.BorrowFlow
