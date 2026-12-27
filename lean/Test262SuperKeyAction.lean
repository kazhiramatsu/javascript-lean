import Test262SuperKeyRealm

/-!
Use the converted key in a single unmodified reference for each read,
put, update and compound write. Successful writes must obtain true
from the internal [[Set]] before checking the script observations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperKey
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open CompoundAccess (constant)
open Objects.Compound.Property (Expression Hooks)
open SuperRef (Change Parent)
open JsProof.Test262.Runtime (Lexeme)

abbrev sum := Compound.ArithmeticNumber.sum
def prefixInc : Objects.Update.Operation := ⟨.inc,.before⟩

def Site.get (s : Site) (h : World) : Option (V × World) := do
  let (.normal value,t) ← Objects.get s.ops.calls h s.first.id (key "p") (.object s.home)
    h.nodes.length | none
  return (value,t)

def Site.set (s : Site) (h : World) (v : V) : Option World := do
  let (.normal true,t) ← Objects.set s.ops.calls h s.first.id (key "p") v (.object s.home)
    h.nodes.length | none
  return t

def Action.execute (s : Site) (h : World) : Action → Option (V × World)
  | .get => s.get h
  | .put rhs => do return (rhs,← s.set h rhs)
  | .add rhs => do
    let (old,t) ← s.get h
    let (.normal result,u) ← Compound.calculate .add t old rhs | none
    return (result,← s.set u result)
  | .inc => do
    let (v,t) ← s.get h
    let (.normal old,u) ← Objects.Compound.convert Compound.arithmetic .sub t v | none
    let result ← Objects.Update.adjust sum .inc old
    return (result,← s.set u result)

inductive Trace (s : Site) (h : World) : Action → V → World → Prop where
  | get : s.change.Gets s.ops h v t → Trace s h .get v t
  | put : s.change.Sets s.ops h v t → Trace s h (.put v) v t
  | add : s.change.Gets s.ops h old t →
    Objects.Compound.Calculated Compound.arithmetic .add t old rhs (.normal v,u) →
    s.change.Sets s.ops u v w → Trace s h (.add rhs) v w
  | inc : s.change.Gets s.ops h raw t →
    Objects.Compound.Converted Compound.arithmetic .sub t raw (.normal old,u) →
    Objects.Update.adjust sum .inc old = some v →
    s.change.Sets s.ops u v w → Trace s h .inc v w

variable {s : Site} {op : Action} {v : V} {h t u w : World}

theorem get_iff : s.get h = some (v,t) ↔ s.change.Gets s.ops h v t := by
  constructor
  · intro ok
    obtain ⟨⟨tag,_⟩,got,done⟩ := unpack ok
    cases tag <;> cases done
    exact Objects.get_iff.mpr got
  · intro ok
    exact repack (Objects.get_iff.mp ok) rfl

theorem set_iff : s.set h v = some t ↔ s.change.Sets s.ops h v t := by
  constructor
  · intro ok
    obtain ⟨⟨tag,_⟩,set,done⟩ := unpack ok
    cases tag with
    | normal b => cases b <;> cases done; exact Objects.set_iff.mpr set
    | _ => cases done
  · intro ok
    exact repack (Objects.set_iff.mp ok) rfl

theorem executed_iff : op.execute s h = some (v,t) ↔ Trace s h op v t := by
  constructor
  · intro ok
    cases op with
    | get => exact .get (get_iff.mp ok)
    | put =>
      rw [Action.execute] at ok
      obtain ⟨_,set,done⟩ := unpack ok
      cases done
      exact .put (set_iff.mp set)
    | add =>
      rw [Action.execute] at ok
      obtain ⟨⟨_,_⟩,got,ok⟩ := unpack ok
      obtain ⟨⟨tag,_⟩,add,ok⟩ := unpack ok
      cases tag <;> try cases ok
      obtain ⟨_,set,done⟩ := unpack ok
      cases done
      exact .add (get_iff.mp got) (Objects.Compound.calculate_iff.mp add) (set_iff.mp set)
    | inc =>
      rw [Action.execute] at ok
      obtain ⟨⟨_,_⟩,got,ok⟩ := unpack ok
      obtain ⟨⟨tag,_⟩,conv,ok⟩ := unpack ok
      cases tag <;> try cases ok
      obtain ⟨_,adj,ok⟩ := unpack ok
      obtain ⟨_,set,done⟩ := unpack ok
      cases done
      exact .inc (get_iff.mp got) (Objects.Compound.convert_iff.mp conv) adj (set_iff.mp set)
  · intro ok
    cases ok with
    | get got => exact get_iff.mpr got
    | put set => exact repack (set_iff.mpr set) rfl
    | add got add set =>
      exact repack (get_iff.mpr got) (repack (Objects.Compound.calculate_iff.mpr add)
        (repack (set_iff.mpr set) rfl))
    | inc got conv adj set =>
      exact repack (get_iff.mpr got) (repack (Objects.Compound.convert_iff.mpr conv)
        (repack adj (repack (set_iff.mpr set) rfl)))

def Action.Ran (strict : Bool) (s : Site) (v : V) (w : World) : Action → Prop
  | .get =>
    SuperRef.evaluate s.ops s.home (constant (.object s.home)) (constant (.object s.index))
      s.heap = some (.normal v,w)
  | .put rhs =>
    Objects.Assignment.Executes (SuperRef.assignment s.ops strict s.home
      (constant (.object s.home)) (constant (.object s.index)) (constant rhs)) s.heap (.normal v,w)
  | .add rhs =>
    Objects.Compound.Executes (SuperRef.compound s.ops strict s.home
      (constant (.object s.home)) (constant (.object s.index)) (constant rhs)
      (fun q b => Compound.calculate b q)) (.binary .add) s.heap (.normal v,w)
  | .inc =>
    Objects.Update.Executes (SuperRef.update s.ops strict s.home (constant (.object s.home))
      (constant (.object s.index)) Compound.arithmetic sum) prefixInc s.heap (.normal v,w)

theorem traced (strict : Bool) (moved : s.Moved h) (trace : Trace s h op v w) :
    op.Ran strict s v w := by
  have cap := moved.2.2.1
  cases trace with
  | get got => exact cap.evaluated got
  | put set => exact cap.assigned set strict
  | add got add set => exact cap.binary strict _ _ got add set
  | inc got conv adj set => exact cap.updated strict _ prefixInc sum got conv adj set
end JsProof.Test262.SuperKey
