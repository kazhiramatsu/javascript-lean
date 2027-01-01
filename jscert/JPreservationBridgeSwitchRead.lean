import JPreservationBridgeSwitchModern

/-!
Read case and optional surrounding loop shapes from the actual
completion AST. The common Grammar then checks all lexemes against
the reconstructed syntax, including every unselected case and
every semicolon before a transfer.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Cases
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

open JsProof.Test262.Completions.Flow (Statement)
open JsProof.Test262.Runtime (Lexeme)
open Total.Heap
open JsProof.Test262.Completions.Flow (evaluate Listed)
open JsProof.Test262.Completions (Assertion Observation World)

open JsProof.Test262.Completions (Completion Exit Event returned)
open JsProof.Test262.Completions.Flow (driver)
open Series (Plan)
variable {cfg : Input} {st : St} {cx : Ctx}
open Posted (Jump)
open Statements (Component Grammar Law Linked)
open Switch (Exact)
open JsProof.Test262.Completions.Flow (evaluation_grows)

abbrev Entries := List (Completions.Flow.Clause Statement)

def line : (xs : List Statement) → Option (Image Line.items xs)
  | [] => some ⟨⟨[],.ordinary⟩,rfl⟩
  | [.jump (.stop none)] => some ⟨⟨[],.stop⟩,rfl⟩
  | [.jump (.next none)] => some ⟨⟨[],.more⟩,rfl⟩
  | .value v :: xs => do
    let a ← constant v
    let t ← line xs
    return ⟨⟨a.val :: t.val.front,t.val.mode⟩,by
      conv => lhs; rw [a.property,t.property]
      rfl⟩
  | _ => none

def segment : (s : Statement) → Option (Image (fun z : Segment => Statement.block z.items) s)
  | .block [.block xs] => do
    let a ← line xs
    return ⟨⟨a.val,true⟩,by (conv => lhs; rw [a.property]); rfl⟩
  | .block xs => do
    let a ← line xs
    return ⟨⟨a.val,false⟩,by (conv => lhs; rw [a.property]); rfl⟩
  | _ => none

def rows : (xs : Entries) → Option (Image (fun ys => clauses (trail ys)) xs)
  | [] => some ⟨[],rfl⟩
  | (some v,p) :: xs => do
    let key ← selector v
    let body ← segment p
    let tail ← rows xs
    return ⟨⟨key.val,body.val⟩ :: tail.val,by
      conv => lhs; rw [key.property,body.property,tail.property]
      rfl⟩
  | _ => none

def Plain.read : (s : Statement) → Option (Image (fun x : Plain => x.layout.statement) s)
  | .switchOn v xs => do
    let key ← selector v
    let tail ← Cases.rows xs
    return ⟨⟨key.val,tail.val⟩,by
      conv => lhs; rw [key.property,tail.property]
      rfl⟩
  | _ => none

structure Decoder (α : Type) where
  layout : α → Layout
  read : (s : Statement) → Option (Image (fun x => (layout x).statement) s)
  valid : ∀ x {cfg}, Projects (Execution.Derives cfg) → Valid cfg (layout x)

variable {α : Type}

abbrev Decoder.Wrapped (d : Decoder α) := {v : Bool × α // (d.layout v.2).eligible v.1}

def Decoder.component (d : Decoder α) (v : d.Wrapped) :=
  (d.layout v.val.2).component v.val.1

def Decoder.last (d : Decoder α) : (s : Statement) →
    Option (Image (fun x => (d.component x).statement) s)
  | .once [] (.block [p]) => do
    let x ← d.read p
    if ok : (d.layout x.val).eligible true then
      return ⟨⟨(true,x.val),ok⟩,by (conv => lhs; rw [x.property]); rfl⟩
    else none
  | p => do
    let x ← d.read p
    if ok : (d.layout x.val).eligible false then
      return ⟨⟨(false,x.val),ok⟩,x.property⟩
    else none

def Decoder.grammar (d : Decoder α) : Grammar d.Wrapped := ⟨d.component,d.last⟩

theorem Decoder.sound (d : Decoder α) (bridge : Projects (Execution.Derives cfg)) :
    d.grammar.fragment.Sound cfg :=
  Grammar.sound bridge (fun x => (d.valid x.val.2 bridge).law bridge x.property)

def withoutDefault : Decoder Plain := ⟨Plain.layout,Plain.read,fun p => p.valid⟩

def complete := Outer.complete.merge withoutDefault.grammar.fragment
def allAgreement := complete.classify

theorem complete_sound (bridge : Projects (Execution.Derives cfg)) : complete.Sound cfg :=
  Fragment.Sound.merge (Outer.complete_sound bridge) (withoutDefault.sound bridge)

theorem prior_unchanged {strict : Bool} {a : Assertion} {b : Bool}
    (found : Outer.allAgreement strict a = some b) : allAgreement strict a = some b := by
  unfold Outer.allAgreement at found
  simp only [allAgreement,complete,Fragment.merge,found]

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Cases
