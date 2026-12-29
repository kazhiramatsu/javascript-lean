import Test262LiteralBigIntRead
import ObjectClassDefine

/-!
Use ordinary own-property definition and the shared class method and property rules. Reads require actual data descriptors. Missing properties and unexpected accessors cannot introduce a successful comparison. Construct reads C.prototype before allocating the instance.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralBigInt
open Values (Text Datum)
open Objects (Key ObjectId Heap Descriptor Object)
open GeneratorMeta (num str key ascii fn unpack repack)
open LiteralMethod (Closure Registry fresh retrieve Probe)

open Objects (Search search search_iff)
open Objects.ClassDefinition (Defined install install_iff)

abbrev Store := Heap (Registry Text)
def initial : Store := {nodes := LiteralMethod.baseNodes,extra := []}

def text (s : Text) : V := .primitive (.text s)
def bit (v : Bool) : V := .primitive (.flag v)

def define (h : Store) (id : ObjectId) (k : Key) (d : Descriptor) : Option Store := do
  let (.normal (.object i),t) ← install h id k d | none
  guard (i == id)
  pure t

theorem defined {h id k d t} : define h id k d = some t ↔ Defined h id k d t := by
  constructor
  · intro ok
    obtain ⟨⟨ans,u⟩,made,ok⟩ := unpack ok
    cases ans with
    | normal v =>
      cases v with
      | object i =>
        obtain ⟨_,eq,ok⟩ := unpack ok
        have same := Nat.eq_of_beq_eq_true (GeneratorMeta.guarded eq)
        cases ok
        subst i
        exact install_iff.mp made
      | _ => cases ok
    | _ => cases ok
  · intro spec
    exact repack (install_iff.mpr spec) (repack
      (show guard ((id == id) = true) = some () by change guard (Nat.beq id id = true) = some (); rw [Nat.beq_refl]; rfl) rfl)

def read (h : Store) (id : ObjectId) (k : Key) : Option (ObjectId × V) := do
  let some ⟨owner,.data v ..⟩ ← search h id k (h.nodes.length+1) | none
  pure (owner,v)

theorem ordinary_get {h id k owner v} (ok : read h id k = some (owner,v)) :
    (∃ w e c, Search h id k (h.nodes.length+1) (some ⟨owner,.data v w e c⟩)) ∧
    ∀ hooks, Objects.Get hooks h id k (.object id) (h.nodes.length+1) (.normal v,h) := by
  obtain ⟨hit,found,ok⟩ := unpack ok
  cases hit with
  | none => cases ok
  | some hit =>
    obtain ⟨i,d⟩ := hit
    cases d with
    | data val w e c =>
      cases ok
      have step := search_iff.mpr found
      exact ⟨⟨w,e,c,step⟩,fun _ => ⟨_,step,.data⟩⟩
    | _ => cases ok

def create (h : Store) (s : Text) (v : V) : Option (ObjectId × Store) := do
  let (i,t) := h.allocate fresh
  pure (i,← define t i (.string s) (.fresh v))

theorem created {h s v i t} (ok : create h s v = some (i,t)) :
    h.node i = none ∧ Defined (h.allocate fresh).2 i (.string s) (.fresh v) t ∧
    ∀ hooks, Objects.Get hooks t i (.string s) (.object i) 1 (.normal v,t) := by
  obtain ⟨_,made,ok⟩ := unpack ok
  cases ok
  have d := defined.mp made
  exact ⟨h.allocate_fresh fresh,d,fun hooks => d.get hooks _ 0⟩

def classBase (h : Store) : Option (ObjectId × ObjectId × Store) := do
  let (base,t) := h.allocate fresh
  let (ctor,u) := t.allocate (fn GeneratorMeta.functionProto "C" 0 [GeneratorMeta.link base false])
  let w ← define u base (key "constructor") (.data (.object ctor) true false true)
  pure (ctor,base,w)

def construct (h : Store) (ctor : ObjectId) : Option (ObjectId × Store) := do
  let (owner,.object base) ← read h ctor (key "prototype") | none
  guard (owner == ctor)
  pure (h.allocate {prototype := some base})

theorem constructed {h ctor i t} (ok : construct h ctor = some (i,t)) :
    ∃ base, (∀ hooks, Objects.Get hooks h ctor (key "prototype") (.object ctor)
      (h.nodes.length+1) (.normal (.object base),h)) ∧
    h.node i = none ∧ t.node i = some {prototype := some base} ∧ t.extra = h.extra := by
  obtain ⟨⟨owner,v⟩,seen,ok⟩ := unpack ok
  cases v with
  | object base =>
    obtain ⟨_,_,ok⟩ := unpack ok
    cases ok
    exact ⟨base,(ordinary_get seen).2,h.allocate_fresh {prototype := some base},h.node_allocate {prototype := some base},rfl⟩
  | _ => cases ok

end JsProof.Test262.LiteralBigInt
