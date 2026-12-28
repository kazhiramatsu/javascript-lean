import Test262TypedCallbackChangeRead

/-!
The index and newVal both start as exact small integers. The loop
count supplies newVal immediately before the postfix increment. Read
the old cell and do the fixed rewrite before the current-index Set.
The constructor helper explicitly excludes its immutable factory.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCallbackChange
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method checks logInit
  expected binding index logTest ret close)

open TypedArrayUpdate (Image Mirrors Frame image)
open TypedArrayWrite (Layout State fromView fromHeap)
open TypedCallback (Target Inherited Species sinkId)
open TypedArrays.Callback (Traversal)


def counter (f : Family) (n : Nat) : Datum :=
  if f = .big then .big (.ofNat n) else .number (.ofNat n)

def Program.actions (p : Program) (calls i : Nat) (value : Datum) : Option (List Step × Datum) := do
  guard (calls < 4096 ∧ i < p.cells.length)
  let length := if p.up then [Step.length p.cells.length] else []
  let test := if p.up then decide (i + 1 < p.cells.length) else decide (0 < i)
  let atNext := if p.up then i+1 else i-1
  match p.change with
  | .adjacent d wanted =>
    let edits := if test then [Step.set atNext d] else []
    guard (value = wanted)
    return (length ++ edits,p.result)
  | .reflect fixed reset =>
    let edit := Step.set i (counter p.family calls)
    if test then
      guard (0 < calls)
      return (length ++ [.read atNext (counter p.family (calls-1)),.set fixed reset,edit],p.result)
    return (length ++ [edit],p.result)

def Program.task (p : Program) : Task where
  family := p.family
  via := true
  cells := p.cells
  method := p.method
  extra := p.extra.map .primitive
  body := p.actions
  post := p.post

def verify (p : Program) := p.task.check
def Passed (p : Program) := Ran p.task

theorem sound {p : Program} (ok : verify p = true) : Passed p := ran ok

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {raw header body : String} {ts : Tokens} {p : Program}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,parsed,sound ok⟩
end JsProof.Test262.TypedCallbackChange
