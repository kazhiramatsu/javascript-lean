import Test262KeyedEffectsRecord

/-!
Construct and resolve the Set receiver once. The argument's effectful
record acquisition precedes the size comparison and the initial copy.
The completed execution returns both the answer and the mutated source.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Answer := Keyed.Combine.Answer

def init (x : Exercise) : KeyedTable.Initial :=
  .array (x.input.map fun d => .atom (.literal d))

def method (x : Exercise) (s : KeyedTable.State) (i : ObjectId) :=
  KeyedTable.verifyRead s.heap i (key x.op.method.label) (.object (KeyedRecord.method x.op))

structure Base where
  store : KeyedTable.State
  receiver : ObjectId
  data : Keyed.Table

def build (x : Exercise) : Option Base := do
  let (.object i,s) ← KeyedTable.construct KeyedCombine.start (.direct .set) (init x) | none
  let some ⟨.set,xs⟩ := s.table i | none
  method x s i
  KeyedTable.locate s i .set .add
  KeyedTable.locate s i .set .delete
  return ⟨s,i,xs⟩

def Built (x : Exercise) (b : Base) :=
  KeyedTable.Constructed KeyedCombine.start (.direct .set) (init x) (.object b.receiver) b.store ∧
    b.store.table b.receiver = some ⟨.set,b.data⟩ ∧
    ClassBoxed.Data b.store.heap b.receiver (key x.op.method.label) (.object (KeyedRecord.method x.op)) ∧
    KeyedTable.Located b.store b.receiver .set .add ∧
    KeyedTable.Located b.store b.receiver .set .delete

structure Observation where
  base : Base
  answer : Answer
  final : Effects
  nodes : List Object

def drive (arg : Protocol) (x : Exercise) : Option Observation := do
  let b ← build x
  let (r,h) ← acquire b.store arg b.receiver b.data
  let (out,z) ← Keyed.Combine.run (hooks arg) x.op 132 h.extra (.start r.size)
  return ⟨b,out,z,h.nodes⟩

def Driven (arg : Protocol) (x : Exercise) (obs : Observation) :=
  Built x obs.base ∧ ∃ r h, Acquired obs.base.store arg obs.base.data r h ∧
    obs.nodes = h.nodes ∧ Keyed.Combine.Runs (hooks arg) x.op h.extra (.start r.size) obs.answer obs.final

variable {x : Exercise} {b : Base} {arg : Protocol} {obs : Observation}

theorem build_iff : build x = some b ↔ Built x b := by
  constructor
  · intro ok
    obtain ⟨⟨v,s⟩,made,ok⟩ := unpack ok
    cases v with
    | object i =>
      cases table : s.table i with
      | none => dsimp only at ok;rw [table] at ok;cases ok
      | some item =>
        obtain ⟨kind,xs⟩ := item
        dsimp only at ok
        rw [table] at ok
        cases kind <;> try contradiction
        obtain ⟨_,fn,ok⟩ := unpack ok
        obtain ⟨_,add,ok⟩ := unpack ok
        obtain ⟨_,del,done⟩ := unpack ok
        cases done
        exact ⟨KeyedTable.construct_iff.mp made,table,KeyedTable.verify_iff.mp fn,
          KeyedTable.locate_iff.mp add,KeyedTable.locate_iff.mp del⟩
    | _ => cases ok
  · rintro ⟨made,table,fn,add,del⟩
    refine repack (KeyedTable.construct_iff.mpr made) ?_
    dsimp only
    rw [table]
    exact repack (KeyedTable.verify_iff.mpr fn)
      (repack (KeyedTable.locate_iff.mpr add) (repack (KeyedTable.locate_iff.mpr del) rfl))

theorem Built.valid (ok : Built x b) : Keyed.Valid b.store.reg .set b.data := by
  obtain ⟨_,_,_,eq,hit,valid⟩ := ok.1.valid
  cases eq
  rw [ok.2.1] at hit
  cases hit;exact valid

theorem drive_sound (ok : drive arg x = some obs) : Driven arg x obs := by
  obtain ⟨_,setup,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,record,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,ran,done⟩ := unpack ok
  cases done
  have proof := build_iff.mp setup
  exact ⟨proof,_,_,(acquire_iff proof.2.1).mp record,rfl,Keyed.Combine.run_sound ran⟩

theorem Driven.valid (ok : Driven arg x obs) :
    Keyed.Valid obs.base.store.reg .set obs.final.live ∧ obs.answer.good obs.base.store.reg := by
  obtain ⟨base,_,_,record,_,run⟩ := ok
  have start := record.valid base.valid
  exact ⟨runs_live run start,run.valid start fun _ opened => opened_valid opened start⟩
end JsProof.Test262.KeyedEffects
