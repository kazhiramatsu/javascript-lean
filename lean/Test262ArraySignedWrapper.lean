import Test262ArraySignedRead
import Test262ClassBoxedConstruct

/-!
Direct construction of new Number(0). The internal slot only has to
survive through the next comparison. The projected method table
remembers its value separately from public properties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySigned
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish)
open Assignments (ascii)
open Assign (lengthKey indexKey)
open Iteration
open Conversion (valueOfKey toStringKey)
open ArrayJoin (joinKey)

open ArrayCoercion (src Memory Book inert)
open Compound.ArithmeticNumber (quotient)
open KeyedTable.Read (number)

def function := 13
def proto := 14
def ctor := 15
def protoKey := key "prototype"

def attach (h : Memory) : Memory :=
  let p : Object :=
    { prototype := some ArrayCoercion.objectProto,
      properties := [(valueOfKey,.data (.object function) true false true)] }
  let c : Object := { properties := [(protoKey,.data (.object proto) false false false)] }
  { h with nodes := h.nodes ++ [{},p,c] }

def start (m : Method) := (ArrayCoercion.start (.borrowed m)).map attach

def Started (m : Method) (h : Memory) :=
  ∃ u, ArrayCoercion.Started (.borrowed m) u ∧ attach u = h

theorem started {m h} (ok : start m = some h) : Started m h := by
  obtain ⟨u,set,e⟩ := Assign.map_some ok
  exact ⟨u,ArrayCoercion.started set,e⟩

def remember (b : Book) (i : Nat) (v : V) : Book :=
  match v with
  | .primitive (.number n) => ⟨⟨i,some (function,.give (.number n)),none⟩,[]⟩
  | _ => b

def fresh := Assign.freshBox (fun _ => some proto) remember

def wrap (h : Memory) : Option (V × Memory) := do
  guard (decide (Indexed.read h ctor protoKey = some (.object proto)))
  let (.normal i,t) ← fresh h (num 0) | none
  return (.object i,t)

inductive Wrapped (h : Memory) : V → Memory → Prop where
  | make :
      ClassBoxed.convert [num 0] .number = some (.boxed (num 0)) →
      Get inert h ctor protoKey (.object ctor) h.nodes.length (.normal (.object proto),h) →
      fresh h (num 0) = some (.normal i,t) →
      h.node i = none →
      t.node i = some (Boxing.blank proto) →
      t.extra = remember h.extra i (num 0) →
      (∀ j o, h.node j = some o → t.node j = some o) →
      Wrapped h (.object i) t

theorem wrapped {h v t} (ok : wrap h = some (v,t)) : Wrapped h v t := by
  obtain ⟨_,found,ok⟩ := unpack ok
  obtain ⟨⟨out,_⟩,alloc,e⟩ := unpack ok
  cases out with
  | normal =>
    cases e
    obtain ⟨i,o,r,eq,new,node,slot,kept⟩ := Assign.freshBox_effect alloc
    cases eq
    cases r
    exact .make rfl (Indexed.get_data (of_decide_eq_true (guarded found)) _) alloc new node slot kept
  | _ => cases e

theorem inherited {h i t} (ctorCall : Wrapped h (.object i) t)
    (found : ∃ p, h.node proto = some p ∧
      p.own valueOfKey = some (.data (.object function) true false true)) :
    Search t i valueOfKey 2 (some ⟨proto,.data (.object function) true false true⟩) ∧
    ArrayCoercion.calling t (.object function) (.object i) [] =
        some (.normal (num 0),ArrayCoercion.mark t .number) := by
  cases ctorCall with
  | make _ _ _ _ node slot kept =>
    obtain ⟨p,atProto,own⟩ := found
    refine ⟨.parent node rfl rfl (.own (kept _ _ atProto) own),?_⟩
    have active : t.extra.active.id = i := by rw [slot];rfl
    rw [ArrayCoercion.calling,active,decide_eq_true (rfl : Objects.Value.object i = .object i),slot]
    rfl

def input (h : Memory) : Input → Option (V × Memory)
  | .primitive n => some (.primitive (.number n),{h with extra := {}})
  | .boxed _ => wrap h

inductive Supplied (h : Memory) : Input → V → Memory → Prop where
  | primitive : Supplied h (.primitive n) (.primitive (.number n)) {h with extra := {}}
  | object : Wrapped h v t → Supplied h (.boxed b) v t

theorem supplied {h a v t} (ok : input h a = some (v,t)) : Supplied h a v t := by
  cases a with
  | primitive => cases ok; exact .primitive
  | boxed => exact .object (wrapped ok)
end JsProof.Test262.ArraySigned
