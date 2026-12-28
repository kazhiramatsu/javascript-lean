import Test262TypedSpeciesGateRead

/-!
The checker distinguishes the two subarray argument lists. The
shared typed creation rules prove rejection independently of the
element kind, host endianness and constructor argument factory.
Calls after an abrupt completion continue on the actual retained heap
only when the corresponding assert.throws succeeded.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpeciesGate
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

open TypedArrays.Species (Arguments Produced)
open TypedArrayStates (Layout)
open TypedArrayFamily (Family)
open TypedCallback (Parts compatible)
open TypedCallback.Read (nat create)
open SpeciesConstructor (ctorKey Selected)
open TypedSpecies (Input Memory Edit Site Op Failure Changed Began Complete)
open TypedSpecies.Read (ctor box species define input literal assertion write endAll)

def invoke (a : Input) (auto : Bool) (h : Memory)
    (op : TypedSpecies.Op) (expected : Failure) : Option Memory := do
  let args ← TypedSpecies.request a auto op
  let (result,t) ← TypedSpecies.reject args h
  guard (decide (result = expected))
  return t

-- A counted callback increments by one at each visit. Map enters
-- the loop only once allocation has returned normally.
def mapVisits (n : Nat) : Objects.Completion TypedArrays.Witness → List Nat
  | .normal _ => List.range n
  | _ => []

def countedMap (a : Input) (auto : Bool) (h : Memory) (count : Nat) : Option Memory := do
  let args ← TypedSpecies.request a auto (.map .undef)
  let (bad,t) ← TypedSpecies.reject args h
  guard (decide (bad = .testError))
  guard (decide ((mapVisits a.cells.length bad.completion).length = count))
  return t

def step (a : Input) (auto : Bool) (h : Memory) : Cmd → Option Memory
  | .change edit => TypedSpecies.applyEdit h edit
  | .invoke op bad => invoke a auto h op bad
  | .countMap n => countedMap a auto h n

def execute (a : Input) (auto : Bool) (h : Memory) : List Cmd → Option Memory
  | [] => some h
  | x::xs => do execute a auto (← step a auto h x) xs

def Program.run (p : Program) (auto : Bool) :=
  execute p.source auto TypedSpecies.initial p.steps

def verify (p : Program) := p.source.valid && (p.run false).isSome && (p.run true).isSome

inductive Action (a : Input) (k : Element) (f : Factory) (le : Bool)
    (mem : DataViews.Bytes) (h : Memory) : Cmd → Memory → Prop where
  | changed : Changed h x t → Action a k f le mem h (.change x) t
  | counted :
      TypedSpecies.Inherited (a.sample.request.layout k f) (.map .undef) →
      Began a k f le mem (.map .undef) args →
      Produced (TypedSpecies.ops k) (TypedSpecies.original a k f) args h
        (Failure.testError.completion,t) →
      mapVisits a.cells.length Failure.testError.completion = [] → n = 0 →
      Action a k f le mem h (.countMap n) t
  | attempted {op : TypedSpecies.Op} {bad : Failure} :
      TypedSpecies.Inherited (a.sample.request.layout k f) op →
      Began a k f le mem op args →
      Produced (TypedSpecies.ops k) (TypedSpecies.original a k f) args h (bad.completion,t) →
      Action a k f le mem h (.invoke op bad) t

inductive Ran (a : Input) (k : Element) (f : Factory) (le : Bool) (mem : DataViews.Bytes) :
    Memory → List Cmd → Memory → Prop where
  | nil : Ran a k f le mem h [] h
  | next : Action a k f le mem h x t → Ran a k f le mem t xs u → Ran a k f le mem h (x::xs) u

def Passed (p : Program) :=
  Complete p.source (fun k f le mem => ∃ t,
    Ran p.source k f le mem TypedSpecies.initial p.steps t) false

variable {a : Input} {k : Element} {f : Factory} {le : Bool} {mem : DataViews.Bytes}
  {h t : Memory}

theorem performed (valid : a.valid = true) (ready : Prepared a.sample k f le mem)
    (ok : step a (TypedArraySetup.tracks f) h x = some t) : Action a k f le mem h x t := by
  cases x with
  | change e => exact .changed (TypedSpecies.changed ok)
  | countMap n =>
    obtain ⟨args,start,rest⟩ := unpack ok
    obtain ⟨⟨result,t⟩,rejection,rest⟩ := unpack rest
    obtain ⟨_,same,rest⟩ := unpack rest
    obtain ⟨_,visits,done⟩ := unpack rest
    have eq := of_decide_eq_true (guarded same)
    subst result
    cases done
    exact .counted (TypedSpecies.lookup _ _) (TypedSpecies.began valid ready start)
      (TypedSpecies.rejected (TypedSpecies.original a k f) rfl rejection) rfl
      (of_decide_eq_true (guarded visits)).symm
  | invoke op bad =>
    obtain ⟨args,start,rest⟩ := unpack ok
    obtain ⟨⟨result,t⟩,rejection,rest⟩ := unpack rest
    obtain ⟨_,matchesTag,done⟩ := unpack rest
    have eq := of_decide_eq_true (guarded matchesTag)
    cases eq;cases done
    exact .attempted (TypedSpecies.lookup _ _) (TypedSpecies.began valid ready start)
      (TypedSpecies.rejected (TypedSpecies.original a k f) rfl rejection)

theorem ran (valid : a.valid = true) (ready : Prepared a.sample k f le mem)
    (ok : execute a (TypedArraySetup.tracks f) h xs = some t) : Ran a k f le mem h xs t := by
  induction xs generalizing h with
  | nil => cases ok;exact .nil
  | cons x xs ih =>
    obtain ⟨u,first,rest⟩ := unpack ok
    exact .next (performed valid ready first) (ih rest)

theorem sound {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨before,tracks⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨valid,plain⟩ := Bool.and_eq_true_iff.mp before
  apply TypedSpecies.complete valid
  intro k f le mem ready
  have done : (p.run (TypedArraySetup.tracks f)).isSome = true := by
    cases TypedArraySetup.tracks f
    · exact plain
    · exact tracks
  cases run : p.run (TypedArraySetup.tracks f) with
  | none => rw [run] at done;cases done
  | some t => exact ⟨t,ran valid ready run⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {raw header body : String} {ts : Tokens} {p : Program}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,parsed,sound ok⟩
end JsProof.Test262.TypedSpeciesGate
