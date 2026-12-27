import Test262KeyedGroupInspect

/-!
Observations distinguish callbacks and iterator returns from result
checks. An exception can leave visible counter effects but never lets
an observation of a normal return pass.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedGroup
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Groups (Mode)
open ObjectBox (World)
open Keyed.Groups (Request Group Rows Origin End)


def testSize (o : Output) (d : Datum) : Mode → Option Unit
  | .property => do
    let vs ← keys o .property
    guard (decide (num vs.length = Value.primitive d))
  | .collection => do
    let v ← invokeMap o .size []
    guard (decide (v = Value.primitive d))

def SizeIs (o : Output) (d : Datum) : Mode → Prop
  | .property => ∃ vs, KeysRead o vs .property ∧ num vs.length = Value.primitive d
  | .collection => Invoked o (.primitive d) .size []

def localMap (o : Output) := KeyedTable.assign o.env .constant "map" (.object o.id)

def inspect (m : Mode) (r : Registers) (o : Output) : Check → Option Unit
  | .calls _ | .closes _ => none
  | .size d => testSize o d m
  | .distinct => guard (decide (r.input ≠ Value.object o.id))
  | .instance d => do
    let b ← KeyedTable.belongs (localMap o) "map" .map
    guard (decide (flag b = Value.primitive d))
  | .prototype d => do
    let (.normal v,_) ← Lineage.direct o.env.heap o.id | none
    guard (decide (v = Value.primitive d))
  | .inherited d => KeyedTable.verifyRead o.env.heap o.id (key "hasOwnProperty") (.primitive d)
  | .keys xs => do
    let vs ← evalList r.ref xs
    let actual ← keys o m
    guard (decide (actual = vs))
  | .items e xs => do
    let k ← eval r.ref e
    let vs ← evalList r.ref xs
    compare o m k vs

def Inspected (m : Mode) (r : Registers) (o : Output) : Check → Prop
  | .calls _ | .closes _ => False
  | .size d => SizeIs o d m
  | .distinct => r.input ≠ Value.object o.id
  | .instance d => ∃ b, KeyedTable.belongs (localMap o) "map" .map = some b ∧
      (b = true → KeyedTable.Belongs (localMap o) "map" .map) ∧ flag b = Value.primitive d
  | .prototype d => ∃ n, o.env.heap.node o.id = some n ∧
      Prototypes.encode n.prototype = Value.primitive d
  | .inherited d => ClassBoxed.Data o.env.heap o.id (key "hasOwnProperty") (.primitive d)
  | .keys xs => ∃ vs, evalList r.ref xs = some vs ∧ KeysRead o vs m
  | .items e xs => ∃ k vs, eval r.ref e = some k ∧ evalList r.ref xs = some vs ∧ Compared o m k vs

def check (m : Mode) (r : Registers) (u : Option Output) : Check → Option Unit
  | .calls d => guard (decide (num r.calls = Value.primitive d))
  | .closes d => guard (decide (num r.closes = Value.primitive d))
  | c => u.bind fun o => inspect m r o c

def Observed (m : Mode) (r : Registers) (u : Option Output) : Check → Prop
  | .calls d => num r.calls = Value.primitive d
  | .closes d => num r.closes = Value.primitive d
  | c => ∃ o, u = some o ∧ Inspected m r o c

def verify (m : Mode) (r : Registers) (u : Option Output) : List Check → Option Unit
  | [] => some ()
  | c::cs => do
    check m r u c
    verify m r u cs

variable {m : Mode} {r : Registers} {o : Output} {u : Option Output}
  {c : Check} {cs : List Check} {d : Datum}

theorem size_sound (ok : testSize o d m = some ()) : SizeIs o d m := by
  cases m with
  | property =>
    obtain ⟨_,read,eq⟩ := unpack ok
    exact ⟨_,keys_sound read,of_decide_eq_true (guarded eq)⟩
  | collection =>
    obtain ⟨_,read,eq⟩ := unpack ok
    cases of_decide_eq_true (guarded eq)
    exact invokeMap_sound read

theorem inspect_sound (ok : inspect m r o c = some ()) : Inspected m r o c := by
  cases c with
  | calls | closes => cases ok
  | size => exact size_sound ok
  | distinct => unfold Inspected;exact of_decide_eq_true (guarded ok)
  | «instance» =>
    obtain ⟨_,test,eq⟩ := unpack ok
    exact ⟨_,test,fun yes => KeyedTable.belongs_iff.mp (yes ▸ test),of_decide_eq_true (guarded eq)⟩
  | prototype =>
    obtain ⟨⟨v,_⟩,test,eq⟩ := unpack ok
    cases v <;> try cases eq
    obtain ⟨_,node,h⟩ := Lineage.direct_iff.mp test
    cases h
    exact ⟨_,node,of_decide_eq_true (guarded eq)⟩
  | inherited => exact KeyedTable.verify_iff.mp ok
  | keys =>
    obtain ⟨_,expected,more⟩ := unpack ok
    obtain ⟨_,values,eq⟩ := unpack more
    cases of_decide_eq_true (guarded eq)
    exact ⟨_,expected,keys_sound values⟩
  | items =>
    obtain ⟨_,k,more⟩ := unpack ok
    obtain ⟨_,expected,test⟩ := unpack more
    exact ⟨_,_,k,expected,compare_sound test⟩

theorem check_sound (ok : check m r u c = some ()) : Observed m r u c := by
  cases c with
  | calls | closes => unfold Observed;exact of_decide_eq_true (guarded ok)
  | _ =>
    obtain ⟨_,found,test⟩ := unpack ok
    exact ⟨_,found,inspect_sound test⟩

theorem verify_sound (ok : verify m r u cs = some ()) :
    ∀ c, c ∈ cs → Observed m r u c := by
  induction cs with
  | nil => intro c no; cases no
  | cons c cs ih =>
    obtain ⟨⟨⟩,first,rest⟩ := unpack ok
    intro test yes
    cases yes with
    | head => exact check_sound first
    | tail _ mem => exact ih rest test mem
end JsProof.Test262.KeyedGroup
