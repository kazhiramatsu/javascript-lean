import Test262ArrayConcatProxyEffects

/-!
Ordinary assignment supplies an own length or an explicit spreadability
flag. Revocation in a Script and revocation from the trap share one call.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatProxy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorCells.Id (objectCtor)
open Assignments (ascii)
open ArrayEdge.Read (throwing)
open IteratorMutate (setValue assigned)
open ArrayConcatItems (spread spreadKey symbolCtor methodKey Reads)
open Proxies (Link)

def assign (a : Registry) (h : Memory) (x : String) (owner : Nat) (name : Key) (constant : V)
    (property : Key) (value : V) : Option Memory := do
  let i ← lookup h x
  guard (a.plainIds.contains i)
  guard (checkedField h owner name constant)
  setValue h i property value

def Assigned (a : Registry) (h : Memory) (x : String) (owner : Nat) (name : Key) (constant : V)
    (property : Key) (value : V) (t : Memory) :=
  ∃ i, Reads h global (key x) (.object i) ∧ a.plainIds.contains i = true ∧
    Reads h owner name constant ∧
    Set IteratorCells.invoke h i property value (.object i) h.nodes.length (.normal true,t)

theorem wrote {a h x owner name constant property v t}
    (ok : assign a h x owner name constant property v = some t) :
    Assigned a h x owner name constant property v t := by
  obtain ⟨i,resolved,ok⟩ := unpack ok
  obtain ⟨_,ordinary,ok⟩ := unpack ok
  obtain ⟨_,constant,ok⟩ := unpack ok
  exact ⟨i,global_read resolved,guarded ordinary,checked_get (guarded constant),assigned ok⟩

def step (a : Registry) (h : Memory) : Action → Option (Registry × Memory)
  | .decl x make => do
    let (b,i,u) ← a.make h make
    return (b,← bind u x i)
  | .mark x => (assign a h x symbolCtor (key "isConcatSpreadable") (.symbol spread)
      spreadKey (flag true)).map (a,·)
  | .limit x => (assign a h x numberCtor maximumKey maximum lengthKey maximum).map (a,·)
  | .revoke x => do
    let p ← a.handle (← lookup h x)
    return (a,← p.call h)
  | .check c goal => (test a h c goal).map (a,·)

def Effect (a : Registry) (h : Memory) (b : Registry) (t : Memory) : Action → Prop
  | .decl x make => ∃ i u, a.make h make = some (b,i,u) ∧ bind u x i = some t ∧
      Reads t global (key x) (.object i)
  | .mark x => a=b ∧ Assigned a h x symbolCtor (key "isConcatSpreadable") (.symbol spread)
      spreadKey (flag true) t
  | .limit x => a=b ∧ Assigned a h x numberCtor maximumKey maximum lengthKey maximum t
  | .revoke x => a=b ∧ ∃ i p, Reads h global (key x) (.object i) ∧
      a.handle i = some p ∧ p.call h = some t ∧ p.off t
  | .check c goal => a=b ∧ Observation a h c goal t

theorem effect {a h b t task} (ok : step a h task = some (b,t)) : Effect a h b t task := by
  cases task with
  | decl x make =>
    obtain ⟨⟨_,i,u⟩,created,ok⟩ := unpack ok
    obtain ⟨_,bound,ok⟩ := unpack ok
    cases ok
    exact ⟨i,u,created,bound,(entry_created bound).2⟩
  | mark =>
    obtain ⟨_,write,done⟩ := Assign.map_some ok
    cases done
    exact ⟨rfl,wrote write⟩
  | limit =>
    obtain ⟨_,write,done⟩ := Assign.map_some ok
    cases done
    exact ⟨rfl,wrote write⟩
  | revoke =>
    obtain ⟨i,found,ok⟩ := unpack ok
    obtain ⟨p,link,ok⟩ := unpack ok
    obtain ⟨_,cleared,ok⟩ := unpack ok
    cases ok
    exact ⟨rfl,i,p,global_read found,link,cleared,(revoked cleared).2.1⟩
  | check =>
    obtain ⟨_,ran,done⟩ := Assign.map_some ok
    cases done
    exact ⟨rfl,observed ran⟩
end JsProof.Test262.ArrayConcatProxy
