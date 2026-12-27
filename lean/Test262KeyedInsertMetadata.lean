import Test262KeyedInsertRealm

/-!
Callable and descriptor observations for the four 2026 methods. The
primordial helper captures the original method, probes its slot, then
checks name and length in sequence in the resulting store.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedInsert
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Insert (Owner)
open KeyedTable (Brand Leaf Base State)
open ObjectBox (World)

open GeneratorMeta (Probe Probed)

structure Checks where
  writable : Bool
  enumerable : Bool
  configurable : Bool
  deriving Repr, Lean.ToExpr

def Checks.probe (c : Checks) := Probe.descriptor none c.writable c.enumerable c.configurable

inductive Claim where
  | own (property : Text) (q : Probe)
  | ordinary (answer : Datum) (flags : Checks)
  | primordial (name length : Datum) (flags : Checks)
  deriving Repr, Lean.ToExpr

def check (h : GeneratorMeta.World) (id : ObjectId) (k : Key) (q : Probe) :
    Option GeneratorMeta.World := do
  let (_,t) ← q.run h id k
  return t

def Check (h : GeneratorMeta.World) (id : ObjectId) (k : Key) (q : Probe)
    (t : GeneratorMeta.World) := ∃ d, Probed h id k q d t

def start := ClassBoxed.graph realm

def assertion (c : Checks) (d : Datum) :=
  Probe.descriptor (some d) false false c.configurable

def test (a : Site) : Claim → Option Unit
  | .own p q => do
    let _ ← check start a.id (.string p) q
    return ()
  | .ordinary answer c => do
    guard (decide (Value.primitive answer = str "function"))
    let _ ← check start a.proto a.property c.probe
    return ()
  | .primordial name len c => do
    let t ← check start a.proto a.property c.probe
    let u ← check t a.id (key "name") (assertion c name)
    let _ ← check u a.id (key "length") (assertion c len)
    return ()

def Tested (a : Site) : Claim → Prop
  | .own p q => ∃ t, Check start a.id (.string p) q t
  | .ordinary answer c => Value.primitive answer = str "function" ∧
      ∃ t, Check start a.proto a.property c.probe t
  | .primordial name len c => ∃ t u z,
      Check start a.proto a.property c.probe t ∧
      Check t a.id (key "name") (assertion c name) u ∧
      Check u a.id (key "length") (assertion c len) z

def metadata (a : Site) (c : Claim) : Option Unit := do
  KeyedTable.verifyRead realm (KeyedTable.ctor a.owner.kind) (key "prototype") (.object a.proto)
  KeyedTable.verifyRead realm a.proto a.property (.object a.id)
  test a c

def Metadata (a : Site) (c : Claim) :=
  ClassBoxed.Data realm (KeyedTable.ctor a.owner.kind) (key "prototype") (.object a.proto) ∧
  ClassBoxed.Data realm a.proto a.property (.object a.id) ∧
  a.capability = Constructors.Callable.method a.method ∧ Tested a c

variable {a : Site} {c : Claim}

theorem check_sound {h i k q t} (ok : check h i k q = some t) : Check h i k q t := by
  obtain ⟨⟨_,_⟩,run,done⟩ := unpack ok
  cases done;exact ⟨_,GeneratorMeta.probed run⟩

theorem tested (ok : test a c = some ()) : Tested a c := by
  cases c with
  | own =>
    obtain ⟨_,probe,_⟩ := unpack ok
    exact ⟨_,check_sound probe⟩
  | ordinary =>
    obtain ⟨_,tag,more⟩ := unpack ok
    obtain ⟨_,probe,_⟩ := unpack more
    exact ⟨of_decide_eq_true (guarded tag),_,check_sound probe⟩
  | primordial =>
    obtain ⟨_,slot,more⟩ := unpack ok
    obtain ⟨_,name,more⟩ := unpack more
    obtain ⟨_,len,_⟩ := unpack more
    exact ⟨_,_,_,check_sound slot,check_sound name,check_sound len⟩

theorem metadata_sound (ok : metadata a c = some ()) : Metadata a c := by
  obtain ⟨⟨⟩,proto,more⟩ := unpack ok
  obtain ⟨⟨⟩,value,checks⟩ := unpack more
  exact ⟨KeyedTable.verify_iff.mp proto,KeyedTable.verify_iff.mp value,rfl,tested checks⟩
end JsProof.Test262.KeyedInsert
