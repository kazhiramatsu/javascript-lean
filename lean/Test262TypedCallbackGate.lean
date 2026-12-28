import Test262TypedCallbackGateRead

/-!
ECMA-262 (2025) 23.2.3. Validation precedes length capture and
IsCallable. An empty input cannot suppress the callback error, including
find methods and a reduction without an initial accumulator.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCallbackGate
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
open TypedArrayStates (Layout)
open TypedCallback (lookup Inherited)
open TypedCallback.Read (method family named finish raises simple)

open TypedArrays (Capacity validate)

def Candidate.arguments : Candidate → List V
  | .missing => []
  | .scalar d => [.primitive d]
  | .sample => [target]
  | .symbol _ => [.symbol 12]
  | .function => [.object callbackId]
  | .array => [.object secondId]
  | .plain | .regexp => [.object firstId]

def Candidate.callback (x : Candidate) : V := x.arguments.head?.getD .undef

def Candidate.bad : Candidate → Bool
  | .function => false
  | _ => true

theorem not_a_function (l : Layout) (cap : Capacity) (arg : Candidate) :
    arg.bad = true ↔ (l.store cap).callable arg.callback = false := by
  cases arg <;> first | exact ⟨fun _ => rfl,fun _ => rfl⟩ |
    exact ⟨(by intro bad;cases bad),(by intro bad;cases bad)⟩

inductive Decision where
  | receiverError
  | callbackError (length : Nat)
  | continueAt (length : Nat)
  deriving Repr, DecidableEq

def enter (l : Layout) (cap : Capacity) (arg : Candidate) : Decision :=
  let h := l.store cap
  match validate h.slots h.load target with
  | .normal record =>
    let len := record.length.getD 0
    if h.callable arg.callback then .continueAt len else .callbackError len
  | _ => .receiverError

theorem rejects (l : Layout) (cap : Capacity)
    (validated : validate (l.store cap).slots (l.store cap).load target = .normal (l.record cap))
    (length : (l.record cap).length = some n) (arg : Candidate) :
    enter l cap arg = .callbackError n ↔ arg.bad = true := by
  dsimp only [enter]
  rw [validated]
  dsimp only
  rw [length,not_a_function l cap arg]
  cases (l.store cap).callable arg.callback
  · exact ⟨fun _ => rfl,fun _ => rfl⟩
  · exact ⟨(by intro bad;cases bad),(by intro bad;cases bad)⟩

theorem receiver_first (l : Layout) (arg : Candidate) :
    enter l .detached arg = .receiverError := rfl

def verify (p : Program) :=
  !p.assertions.isEmpty && p.sample.check && p.assertions.all (fun a => a.callback.bad)

def Verified (p : Program) (f : Factory) (little : Bool) (k : Element) :=
  let layout := p.sample.request.layout k f
  let cap := Capacity.live (p.sample.request.capacity k)
  ∃ mem, Prepared p.sample k f little mem ∧ ∀ a ∈ p.assertions,
    Inherited layout a.method ∧ (layout.store cap).callable a.callback.callback = false ∧
    enter layout cap a.callback = .callbackError p.source.length

structure Passed (p : Program) : Prop where
  nonempty : p.assertions ≠ []
  constructors : ∀ flags : Features, flags.immutable = false →
    ∀ half little, ∀ f ∈ flags.factories, Visits (Verified p f little) (p.family.elements half)

theorem sound {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨live,ready⟩,checks⟩ := ok
  refine ⟨?_,?_⟩
  · intro empty
    rw [empty] at live
    cases live
  intro flags off half little f selected
  apply TypedArrayFamily.visits_iff.mpr
  intro k member
  have opts : p.sample.options flags = flags.factories := by
    obtain ⟨iterable,resizable,immutable⟩ := flags
    cases off
    cases iterable <;> cases resizable <;> rfl
  rw [← opts] at selected
  obtain ⟨mem,built⟩ := TypedArrayIndex.prepared ready member selected little
  refine ⟨mem,built,?_⟩
  intro a included
  have bad := (Values.checked_all _ _).mp checks a included
  exact ⟨TypedCallback.lookup _ _,(not_a_function _ _ _).mp bad,
    (rejects _ _ built.allocated.validated built.length _).mpr bad⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {raw header body : String} {ts : Tokens} {p : Program}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,parsed,sound ok⟩
end JsProof.Test262.TypedCallbackGate
