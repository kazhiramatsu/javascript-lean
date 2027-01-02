import FlowKeyedValidRound
import FlowLinearQueryChecks
import FlowLinearAsk
import Test262KeyedValidChunks

/-!
Every key is checked in two independent, initially empty receivers.
The first consumes constructor input. The second checks each method
and its result and ends with the tombstone from delete. A reader for
the input pair is arbitrary away from its two indexed data fields.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedValidComposition
open Values Objects Flow.Linear
open Keyed (Table Registered)
open Keyed.RoundTrip (Action)
open KeyedGate (Trace)
variable {reg : Registered} {id : ObjectId} {kind : Keyed.Kind}
  {xs ys : Table} {q : Action} {qs more : List Action}
open KeyedValid
open KeyedValid.Segments (Test Observes Item)
open KeyedValid.Compact (Piece)
open GeneratorMeta (V)
variable {test : Segments.Test} {v : V} {choose : Choices} {g : KeyedValid.Scope} {seen : Bool}
  {pieces tail : List Piece} {parts : List String} {strict : Bool}


open Keyed.RoundTrip (singleton mapActions setActions)

structure Probe where
  reg : Registered
  receiver : ObjectId
  pair : ObjectId
  reader : V → Keyed.Read

def Probe.Good (p : Probe) : Prop := ∀ v,
    p.reader v p.pair (Assign.indexKey 0) = some v ∧
    p.reader v p.pair (Assign.indexKey 1) = some v

def standard (reg : Registered) (id : ObjectId) : Probe :=
  ⟨reg,id,id+1,fun v _ _ => some v⟩

theorem standard_good : (standard reg id).Good := fun _ => ⟨rfl,rfl⟩

def tableIs (plan : Code Table Unit) (table : Table) : Query.Op Unit :=
  (isolate [] plan).bind fun (_,t) => Flow.Linear.require (t = table) (.done ())

theorem table_iff {plan : Code Table Unit} :
    Trace (tableIs plan xs) () () () ↔ Trace plan [] () xs := by
  rw [tableIs,KeyedSchedule.joined]
  constructor
  · rintro ⟨⟨⟨⟩,t⟩,⟨⟩,did,eq⟩
    cases (KeyedSchedule.checked.mp eq).1
    rw [Trace,Query.trace,Query.run] at did
    exact trace_iff.mpr did
  · intro did
    refine ⟨((),xs),(),?_,?_⟩
    · rw [Trace,Query.trace,Query.run];exact trace_iff.mp did
    · exact KeyedSchedule.checked.mpr ⟨rfl,KeyedSchedule.finish.mpr ⟨rfl,rfl⟩⟩

def both (p : Probe) (v : V) (kind : Keyed.Kind) (items : List V)
    (table : Table) (checks : List Action) : Query.Op Unit :=
  (tableIs (KeyedMethods.consume (p.reader v) p.reg kind p.receiver items) table).bind fun _ =>
    tableIs (actions p.reg kind p.receiver checks) (none::table)

theorem both_iff {p : Probe} {items : List V} :
    Trace (both p v kind items xs qs) () () () ↔
      Keyed.Consumes (p.reader v) p.reg kind p.receiver [] items xs ∧
      Keyed.RoundTrip.Trace p.reg kind p.receiver [] qs (none::xs) := by
  rw [both,KeyedSchedule.joined]
  constructor
  · rintro ⟨⟨⟩,⟨⟩,first,second⟩
    exact ⟨KeyedMethods.consumed.mp (table_iff.mp first),actions_iff.mp (table_iff.mp second)⟩
  · rintro ⟨first,second⟩
    exact ⟨(),(),table_iff.mpr (KeyedMethods.consumed.mpr first),
      table_iff.mpr (actions_iff.mpr second)⟩

def trial (p : Probe) (v : V) : Segments.Test → Query.Op Unit
  | .full b =>
    match b.kind with
    | .map => both p v .map [.object p.pair] (singleton v v) (mapActions p.receiver v)
    | .set => both p v .set [v,v] (singleton v (Keyed.canonical v)) (setActions p.receiver v)
  | .shortSet _ =>
    both p v .set [v,v] (singleton v (Keyed.canonical v)) (Segments.shortActions p.receiver v)

theorem trial_complete {p : Probe} (good : p.Good) (ok : Observes v test) :
    Trace (trial p v test) () () () := by
  cases test with
  | shortSet =>
    obtain ⟨first,second⟩ := ok p.reg p.receiver
    exact both_iff.mpr ⟨first _,second⟩
  | full b =>
    rw [trial]
    change Round v b.kind at ok
    cases eq : b.kind with
    | map =>
      rw [eq] at ok
      obtain ⟨first,second⟩ := ok p.reg p.receiver
      exact both_iff.mpr ⟨first _ _ (good v).1 (good v).2,second⟩
    | set =>
      rw [eq] at ok
      obtain ⟨first,second⟩ := ok p.reg p.receiver
      exact both_iff.mpr ⟨first _,second⟩

theorem trial_iff :
    (∀ p : Probe, p.Good → Trace (trial p v test) () () ()) ↔ Observes v test := by
  refine ⟨?_,fun ok _ good => trial_complete good ok⟩
  intro all
  have std := fun reg id => all (standard reg id) standard_good
  cases test with
  | shortSet =>
    intro reg id
    exact ⟨fun get => Keyed.RoundTrip.set_constructor get v,(both_iff.mp (std reg id)).2⟩
  | full b =>
    change Round v b.kind
    cases eq : b.kind with
    | map =>
      intro reg id
      have did := std reg id
      rw [trial,eq] at did
      exact ⟨fun get i => Keyed.RoundTrip.map_constructor get i v,(both_iff.mp did).2⟩
    | set =>
      intro reg id
      have did := std reg id
      rw [trial,eq] at did
      exact ⟨fun get => Keyed.RoundTrip.set_constructor get v,(both_iff.mp did).2⟩

end JsProof.Test262.KeyedValidComposition
