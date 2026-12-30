import Test262GeneratorMetaFacts
import ObjectTag
import ObjectExoticPrimitive

/-!
Creation, observable instance identity and String(iter) via inherited @@toStringTag. The empty arrays retain exactly the length visible to compareArray.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmGeneratorObjects
open Objects
open Values (Text Number Datum)
open GeneratorMeta

-- Enrich the ordinary generator realm's projections with two inherited
-- methods. The only symbol keys queried are @@toStringTag and @@toPrimitive.
def base : World :=
  let h : World := { helpers := .plain, symbol := 2 }
  let (s,t) := h.fresh .builtIn (fn functionProto "toString" 0)
  let (c,u) := t.fresh .builtIn (fn functionProto "call" 1)
  let root : Object := { properties := [hidden "toString" (.object s) true] }
  let p := (u.heap.node functionProto).getD {}
  let fp := p.put (key "call") (.data (.object c) true false true)
  {u with heap := (u.heap.setNode objectProto root).setNode functionProto fp}

def code (n : Nat) : Code := {body := .yieldNumber n}
def frame (n : Nat) : Frame := ⟨code n,none,[]⟩
def defined (h : World) (n : Nat) := (h.generator "g" (code n)).2
def first (n : Nat) := (activation (defined base n) (frame n) (.object 13)).2
def emptyNames (h : World) := (h.fresh .names {properties := [hidden "length" (num 0) true false]}).2
def compared (n : Nat) := emptyNames (emptyNames (first n))
def second (n : Nat) := (activation (compared n) (frame n) (.object 13)).2

theorem started (n : Nat) :
    base.generator "g" (code n) = (14,defined base n) ∧
    (defined base n).apply 14 none [] = some (.object 15,first n) ∧
    (first n).validator (.object 15) = some (.start (frame n)) ∧
    (first n).parent 15 = some (.object 13) ∧
    (first n).data 14 (key "prototype") = some (.object 13) ∧
    (first n).instanceTest (.object 15) 14 = some true ∧
    Chain (first n).heap 13 15 12 true :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,ancestor_iff.mp rfl⟩

theorem names_empty (n : Nat) :
    (first n).heap.node 15 = some {prototype := some 13} ∧
    (compared n).data 16 (key "length") = some (num 0) ∧
    (compared n).data 17 (key "length") = some (num 0) ∧
    (compared n).apply 14 none [] = some (.object 18,second n) ∧
    (compared n).heap.node 18 = none ∧
    (second n).validator (.object 15) = some (.start (frame n)) ∧
    (second n).validator (.object 18) = some (.start (frame n)) ∧
    strict (.object 18) (.object 15) = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def noAccess : Calls Unit := fun _ _ _ h => (.typeError,h)
def tagging : Tagging.Operations Unit where
  realm := ⟨0,fun _ => none,fun h _ _ => h⟩
  brands := ⟨fun _ _ => false,fun _ _ => .ordinary⟩
  slots _ _ := {}
  get h i k receiver := Objects.get noAccess h i k receiver 12

def convert : Conversion.Operations Unit where
  get h i k := Objects.get noAccess h i k (.object i) 12
  callable _ v := v == .object 11
  call h fn receiver args := do
    guard (fn == .object 11 && args.isEmpty)
    Tagging.run tagging h receiver

def rendered (h : World) : Option V := do
  let (.normal v,_) ← Conversion.Exotic.run convert 1 h.heap (some .string) (.object 15) | none
  pure v

theorem inherited_tag (n : Nat) :
    Get noAccess (first n).heap 15 (.symbol 1) (.object 15) 12 (.normal .undef,(first n).heap) ∧
    Get noAccess (first n).heap 15 Conversion.toStringKey (.object 15) 12
      (.normal (.object 11),(first n).heap) ∧
    Get noAccess (first n).heap 15 Tagging.tagKey (.object 15) 12
      (.normal (str "Generator"),(first n).heap) ∧
    Tagging.Describes tagging (first n).heap (.object 15)
      (.normal (str "[object Generator]"),(first n).heap) ∧
    Conversion.Exotic.Converts convert 1 (first n).heap (some .string) (.object 15)
      (.normal (str "[object Generator]"),(first n).heap) ∧
    rendered (first n) = some (str "[object Generator]") :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,Tagging.sound rfl,
    Conversion.Exotic.run_iff.mp rfl,rfl⟩

end JsProof.Test262.SmGeneratorObjects
