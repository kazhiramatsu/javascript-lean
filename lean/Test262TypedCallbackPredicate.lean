import Test262TypedCallbackPredicateRead

/-!
The mutation is applied before the next Get. A successful find
returns its captured argument, including when the callback just
replaced the current element. The compareArray loop checks both length
and indexed reads in ascending order. Subsequent trials are independent
because their local array is reconstructed from the unmodified literal.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCallbackPredicate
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

open TypedCallbackChange (Step Task Ran)
open TypedCallbackChange (Visit Factories selected selected_mem)
open TypedCallbackDetach (predicate)
open TypedCallbackDetach.Read (strictEqual)
open TypedCallbackChange.Read (ending)
open TypedCallback.Read (nat create)
open TypedCallback (Parts compatible)
def Guard.run (i limit : Nat) : Guard → Bool
  | .below => decide (i < limit)
  | .above => decide (i > limit)
  | .equal => decide (i = limit)

def compare (n i : Nat) : Column → List Step
  | [] => [.length n]
  | d::tail => .length n :: .read i d :: compare n (i+1) tail

def Program.copy (p : Program) : Task where
  family := p.family
  via := true
  cells := p.initial
  method := p.method
  extra := none
  body := fun _ i x => do
    let d ← atIndex p.original i
    guard (x = p.captured)
    return ([.set i d],.undef)
  post := .length p.original.length :: compare p.original.length 0 p.original

def Trial.callback (t : Trial) : TypedCallbackChange.Body := fun _ i x =>
  let put := Step.set t.index t.replacement
  match t.test with
  | .constant d => some ([put],d)
  | .conditional op limit needle =>
    let found := ArraySearch.equal .indexOf (.primitive x) (.primitive needle)
    some ((if op.run i limit then [put] else []),.flag found)

def Program.direct (p : Program) (t : Trial) : Task where
  family := p.family
  via := false
  cells := p.original
  method := t.method
  extra := none
  body := t.callback
  expected := some (.primitive t.expected)

def Program.tasks (p : Program) := p.copy :: p.trials.map p.direct
def verify (p : Program) := p.tasks.all Task.check

inductive Commands (f : Factory) (k : Element) (le : Bool) : List Task → Prop where
  | nil : Commands f k le []
  | next : Visit q k (selected q f) le → Commands f k le qs → Commands f k le (q::qs)

def Passed (p : Program) :=
  ∀ flags half little, Factories (fun f k => Commands f k little p.tasks)
    (p.family.elements half) (TypedArraySetup.factories .mutable flags)

theorem commands {qs : List Task} {flags : Features}
    (valid : qs.all Task.check = true)
    (same : ∀ q ∈ qs, q.family = familyName)
    (member : f ∈ TypedArraySetup.factories .mutable flags)
    (kind : k ∈ Family.elements half familyName) (little : Bool) :
    Commands f k little qs := by
  induction qs with
  | nil => exact .nil
  | cons q qs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp valid
    have allowed : k ∈ q.family.elements half := by rw [same q (.head _)];exact kind
    exact .next (TypedCallbackChange.physical (TypedCallbackChange.valid head) allowed
      (selected_mem member q) little) (ih tail fun a h => same a (.tail q h))

theorem common {p : Program} {q : Task} {xs : List Trial}
    (seen : q ∈ xs.map p.direct) : q.family = p.family := by
  induction xs with
  | nil => cases seen
  | cons t ts ih =>
    rcases List.mem_cons.mp seen with head | tail
    · cases head;rfl
    · exact ih tail

theorem sound {p : Program} (ok : verify p = true) : Passed p := by
  intro flags half little
  apply TypedCallbackChange.ordered
  intro f member k kind
  refine commands ok ?_ member kind little
  intro q seen
  rcases List.mem_cons.mp seen with head | tail
  · cases head;rfl
  exact common tail

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {raw header body : String} {ts : Tokens} {p : Program}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,parsed,sound ok⟩
end JsProof.Test262.TypedCallbackPredicate
