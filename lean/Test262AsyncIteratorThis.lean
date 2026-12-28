import Test262AsyncIteratorThisSequence

/-!
Sequential declarations are visible only after their initializers.
The replay supplies a balanced LF fragment tree and a separate
kernel equality for each completed asynchronous operation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorThis
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take text word datum Reader)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)
open IteratorCells (State Memory)
open IteratorCells.Id (root source iterProto arrayProto stringProto arrayIter stringIter)
open IteratorCells (plain)
open Assignment.Closing (returnKey)
open AsyncIteratorReject (Parts)
open AsyncIteratorReject.Assertion (allocate waitOn)
open AsyncFromSync (Payload)
open AsyncIteratorConstruct (Active World Trace Event store ready pull write unit delivered)
open ArrayCallback (bindThis BindsThis)


def collect : Names → List Item → Option (List Loop)
  | _,[.finish] => some []
  | s,.named::xs => do
    guard (!s.obj)
    collect {s with obj:=true} xs
  | s,.token _::xs => do
    guard (!s.sym)
    collect {s with sym:=true} xs
  | s,.call c::xs => do
    guard (s.checked c)
    return c::(← collect s xs)
  | _,_ => none

def assemble (xs : List Item) : Option (List Loop) := do
  let .begin::xs := xs | none
  let cs ← collect {} xs
  guard (!cs.isEmpty && decide (cs.length ≤ 8))
  return cs

inductive Visible : Names → List Item → List Loop → Prop
  | done : Visible s [.finish] []
  | obj : s.obj = false → Visible {s with obj:=true} xs cs → Visible s (.named::xs) cs
  | sym : s.sym = false → Visible {s with sym:=true} xs cs → Visible s (.token d::xs) cs
  | call : s.checked c = true → Visible s xs cs → Visible s (.call c::xs) (c::cs)

private theorem not_true {b : Bool} (ok : (!b) = true) : b = false := by
  cases b <;> first | rfl | cases ok

theorem visible {s : Names} {xs cs} (ok : collect s xs = some cs) : Visible s xs cs := by
  induction xs generalizing s cs with
  | nil => cases ok
  | cons x xs ih =>
    cases x with
    | begin => cases ok
    | finish =>
      cases xs with
      | nil => cases ok;exact .done
      | cons => cases ok
    | named =>
      rw [collect] at ok
      obtain ⟨_,ok,rest⟩ := unpack ok
      exact .obj (not_true (guarded ok)) (ih rest)
    | token =>
      rw [collect] at ok
      obtain ⟨_,ok,rest⟩ := unpack ok
      exact .sym (not_true (guarded ok)) (ih rest)
    | call c =>
      rw [collect] at ok
      obtain ⟨_,valid,tail⟩ := unpack ok
      obtain ⟨_,rest,tail⟩ := unpack tail
      cases tail
      exact .call (guarded valid) (ih rest)

theorem enclosed {xs cs} (ok : assemble xs = some cs) :
    ∃ tail, xs = .begin::tail ∧ Visible {} tail cs ∧ !cs.isEmpty ∧ cs.length ≤ 8 := by
  cases xs with
  | nil => cases ok
  | cons x xs =>
    cases x <;> try cases ok
    unfold assemble at ok
    obtain ⟨_,parsed,ok⟩ := unpack ok
    obtain ⟨_,within,ok⟩ := unpack ok
    cases ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (guarded within)
    exact ⟨_,rfl,visible parsed,a,of_decide_eq_true b⟩

/-- Untrusted cut proposal. The replay checks every leaf and concatenation. -/
def chunks (src : String) : Option (Array (String × Item)) := do
  let mut parts := #[]
  let mut pending : List String := []
  for line in src.splitOn "\n" do
    pending := line :: pending
    unless line.trimAsciiEnd.endsWith ";" || line.trimAsciiEnd.endsWith "{" do continue
    let raw := String.intercalate "\n" pending.reverse
    let some x := read raw | continue
    if let .finish := x then continue
    parts := parts.push (raw,x)
    pending := []
  let raw := String.intercalate "\n" pending.reverse
  let some .finish := read raw | none
  return parts.push (raw,.finish)

def candidate (mode : Bool) (body : String) : Bool :=
  match chunks body with
  | none => false
  | some parts =>
    match assemble (parts.toList.map Prod.snd) with
    | none => false
    | some cs => runAll mode cs

structure Snapshot (s : String) where
  tree : IteratorFragments.Chunk read true s
  program : List Loop
  parse : assemble tree.items = some program

structure Certificate (s : String) (mode : Bool) extends Snapshot s where
  checked : runAll mode program = true

theorem start (mode : Bool) : runAll mode [] = true := rfl

theorem more (mode : Bool) (c : Loop) (tail : List Loop) (hit : c.passed mode = true)
    (rest : runAll mode tail = true) : runAll mode (c::tail) = true := by
  rw [runAll,List.all_cons,Bool.and_eq_true]
  exact ⟨hit,rest⟩

def Pass (mode : Bool) (effective : String) : Prop :=
  ∃ header body items cs, effective = script mode (header ++ body) ∧ headerOK header = true ∧
    IteratorFragments.Spells read true items body ∧ assemble items = some cs ∧ Sequence mode cs

theorem pass {src header body : String} {mode : Bool} (snapshot : Certificate body mode)
    (bind : src = header ++ body) (comment : headerOK header = true) :
    Pass mode (script mode src) :=
  ⟨header,body,_,_,congrArg (script mode) bind,comment,snapshot.tree.source,snapshot.parse,
    sequence_iff.mp snapshot.checked⟩
end JsProof.Test262.AsyncIteratorThis
