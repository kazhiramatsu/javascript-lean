import Test262TypedSpeciesCountRead

/-!
The two length probes observe only their own return value. They share
the same unmodified input and constructor installation. The captured
case separately checks the arguments descriptors and prototype chain.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpeciesCount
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
open TypedArrays (Witness)
open TypedSpecies (Input Memory Edit Site Failure Changed Began Complete request kept
  sourceBuffer outputBuffer resultId original selection initial)
open TypedSpecies.Read (ctor box species define input literal endAll endPass)
open TypedArrays.Species (Sufficient)
open TypedSpecies (customId symbol)
open TypedArraySetup (tracks)
open TypedArrays.Species (number)
open TypedSpeciesRegionArgs (capture stored installed)
open TypedSpeciesDefault (fresh fresh_length emit produced transferable Writes returned)
open DataViews (Bytes zeros)

structure Captured (arity count : Nat) : Prop where
  prototype : TypedSpeciesRegionArgs.Instance (capture (callArgs count) stored)
  formal : TypedSpeciesRegionArgs.formal (callArgs count) 0 = number count
  countRead : ∀ proto, (Objects.Arguments.visible proto (callArgs count)).own Assign.lengthKey =
    some (Objects.Arguments.size arity)
  elementRead : ∀ proto, (Objects.Arguments.visible proto (callArgs count)).own (Assign.indexKey 0) =
    some (.fresh (number count))

theorem captured (n : Nat) : Captured 1 n :=
  ⟨TypedSpeciesRegionArgs.instance_of _,rfl,fun _ => Objects.Arguments.initial_length ..,
    fun p => Objects.Arguments.initial_index p (callArgs n) 0
      (show 1 ≤ Arrays.maxLength by decide) (by decide)⟩

structure Observed (a : Input) (k : Element) (f : Factory) (le : Bool)
    (mem : Bytes) (op : Operation) (needed made : Nat) : Prop where
  lookup : TypedSpecies.Inherited (a.sample.request.layout k f) op.lookup
  produced : Created a k f needed made
  filled : ∃ xs, xs.length = needed ∧ Applied a k f le mem made op xs

def Ran (a : Input) (k : Element) (f : Factory) (le : Bool) (mem : Bytes) (t : Trial) :=
  ∃ needed, Observed a k f le mem t.action needed t.size

inductive Executed (a : Input) (k : Element) (f : Factory) (le : Bool)
    (mem : Bytes) : Task → Prop where
  | capture : Observed a k f le mem op count count → Captured arity count →
      Executed a k f le mem (.captured op arity count)
  | lengths : Ran a k f le mem x → Ran a k f le mem y →
      Executed a k f le mem (.varying x y)

variable {a : Input} {k : Element} {f : Factory} {le : Bool} {mem : Bytes}

theorem ran {t : Trial} (ok : a.valid = true) (inside : k ∈ a.family.elements true)
    (ready : Prepared a.sample k f le mem) (checked : t.check a = true) :
    Ran a k f le mem t := by
  rw [Trial.check] at checked
  cases result : image a t.action with
  | none => rw [result] at checked;cases checked
  | some xs =>
    rw [result] at checked
    obtain ⟨enough,bits⟩ := Bool.and_eq_true_iff.mp checked
    have fits := of_decide_eq_true enough
    exact ⟨xs.length,TypedSpecies.lookup _ _,allocated _ _ _ fits,
      xs,rfl,applied ok inside ready result fits bits⟩

theorem executed {task : Task} (ok : a.valid = true) (inside : k ∈ a.family.elements true)
    (ready : Prepared a.sample k f le mem) (checked : task.check a = true) :
    Executed a k f le mem task := by
  cases task with
  | varying x y =>
    obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp checked
    exact .lengths (ran ok inside ready first) (ran ok inside ready second)
  | captured op arity count =>
    rw [Task.check] at checked
    cases result : image a op with
    | none => rw [result] at checked;cases checked
    | some xs =>
      rw [result] at checked
      obtain ⟨same,bits⟩ := Bool.and_eq_true_iff.mp checked
      obtain ⟨rfl,rfl⟩ := of_decide_eq_true same
      have fits := Nat.le_refl xs.length
      exact .capture ⟨TypedSpecies.lookup _ _,allocated _ _ _ fits,
        xs,rfl,applied ok inside ready result fits bits⟩ (captured _)

def Passed (p : Program) :=
  TypedSpeciesRegionArgs.Installed ∧
    Complete p.source (fun k f le mem => Executed p.source k f le mem p.task) false

theorem sound {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨good,checked⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨installed,TypedSpeciesDefault.uniform good fun _ _ _ _ inside ready =>
    executed good inside ready checked⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {raw header body : String} {ts : Tokens} {p : Program}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,parsed,sound ok⟩
end JsProof.Test262.TypedSpeciesCount
