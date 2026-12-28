import Test262TypedSpeciesDefaultRead

/-!
Execute every definition, method and subsequent assertion in order.
The special receiver name is reused only when the previous result can
no longer be reached from any source expression. An inherited getter
retains its descriptor and the lexical calls binding across the test.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpeciesDefault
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

def reset (h : Memory) (n : Nat) : Memory := {h with extra:={h.extra with counter:=n}}

def step (a : Input) (auto : Bool) (h : Memory) : Cmd → Option Memory
  | .setup e => TypedSpecies.applyEdit h e
  | .run op => run a auto op h
  | .counter n => if h.extra.counter = n then some h else none
  | .reset n => some (reset h n)
  | .prototype => do
    let src ← h.node 0
    let dst ← h.node resultId
    guard (decide (dst.prototype = src.prototype))
    return h
  | .property expected => do
    let (.normal v,t) ← get TypedSpecies.call h resultId ctorKey (.object resultId) 4 | none
    guard (decide (expected.getD v = v))
    return t

def execute (a : Input) (auto : Bool) (h : Memory) : List Cmd → Option Memory
  | [] => some h
  | x::xs => do execute a auto (← step a auto h x) xs

def Program.exec (p : Program) (auto : Bool) := execute p.source auto initial p.steps

def verify (p : Program) := p.source.valid && (p.exec false).isSome && (p.exec true).isSome

inductive Action (a : Input) (k : Element) (f : Factory) (le : Bool)
    (mem : DataViews.Bytes) (h : Memory) : Cmd → Memory → Prop where
  | edit : Changed h e t → Action a k f le mem h (.setup e) t
  | ran : Completed a k f le mem op h t → Action a k f le mem h (.run op) t
  | count : h.extra.counter = n → Action a k f le mem h (.counter n) h
  | resetCount : Action a k f le mem h (.reset n) (reset h n)
  | proto : h.node 0 = some src → h.node resultId = some dst → dst.prototype = src.prototype →
      Action a k f le mem h .prototype h
  | property {expected : Option V} :
      Get TypedSpecies.call h resultId ctorKey (.object resultId) 4 (.normal v,t) →
      expected.getD v = v → Action a k f le mem h (.property expected) t

inductive Executed (a : Input) (k : Element) (f : Factory) (le : Bool)
    (mem : DataViews.Bytes) : Memory → List Cmd → Memory → Prop where
  | nil : Executed a k f le mem h [] h
  | next : Action a k f le mem h x t → Executed a k f le mem t xs u →
      Executed a k f le mem h (x::xs) u

variable {a : Input} {k : Element} {f : Factory} {le : Bool} {mem : DataViews.Bytes}
    {h t : Memory}

theorem performed (valid : a.valid = true) (includes : k ∈ a.family.elements true)
    (built : Prepared a.sample k f le mem)
    (ok : step a (TypedArraySetup.tracks f) h x = some t) : Action a k f le mem h x t := by
  cases x with
  | setup => exact .edit (TypedSpecies.changed ok)
  | run => exact .ran (completed valid includes built ok)
  | counter n =>
    rw [step] at ok
    split at ok
    · rename_i eq;cases ok;exact .count eq
    · cases ok
  | reset => cases ok;exact .resetCount
  | prototype =>
    obtain ⟨src,s,rest⟩ := unpack ok
    obtain ⟨dst,d,rest⟩ := unpack rest
    obtain ⟨_,same,tail⟩ := unpack rest
    cases tail
    exact .proto s d (of_decide_eq_true (guarded same))
  | property expected =>
    obtain ⟨⟨r,u⟩,get,rest⟩ := unpack ok
    cases r with
    | normal v =>
      obtain ⟨_,same,tail⟩ := unpack rest
      cases tail
      exact .property (get_iff.mpr get) (of_decide_eq_true (guarded same))
    | _ => cases rest

theorem ran (valid : a.valid = true) (includes : k ∈ a.family.elements true)
    (built : Prepared a.sample k f le mem)
    (ok : execute a (TypedArraySetup.tracks f) h xs = some t) : Executed a k f le mem h xs t := by
  induction xs generalizing h with
  | nil => cases ok;exact .nil
  | cons x xs ih =>
    obtain ⟨u,first,rest⟩ := unpack ok
    exact .next (performed valid includes built first) (ih rest)

def Passed (direct : Bool) (p : Program) :=
  Complete p.source (fun k f le mem => ∃ t,
    Executed p.source k f le mem initial p.steps t) direct

theorem sound {p : Program} (ok : verify p = true) (direct : Bool) : Passed direct p := by
  obtain ⟨before,tracks⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨valid,plain⟩ := Bool.and_eq_true_iff.mp before
  apply uniform valid
  intro k f le mem includes ready
  have done : (p.exec (TypedArraySetup.tracks f)).isSome = true := by
    cases TypedArraySetup.tracks f
    · exact plain
    · exact tracks
  cases result : p.exec (TypedArraySetup.tracks f) with
  | none => rw [result] at done;cases done
  | some t => exact ⟨t,ran valid includes ready result⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed false p

theorem passBoth {raw header body : String} {ts : Tokens} {p : Program}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,parsed,sound ok false⟩
end JsProof.Test262.TypedSpeciesDefault
