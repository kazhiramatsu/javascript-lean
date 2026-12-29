import Test262TypedFromEditRun
import ObjectExoticPrimitive

/-!
ToPrimitive with a Number hint runs before integer-indexed writes.
Preserve changes to the JS heap, the backing bytes and the current
capacity. This fragment admits only conversions returning Numbers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedStaticEdit
open Objects Values
open GeneratorMeta (V unpack guarded)
open TypedFromEdit (State Memory saved)
open TypedArrayWrite (Layout)
open Conversion.Exotic (run Converts)
open Assign (indexKey)

def symbol := Symbols.Constant.toPrimitive.id
abbrev Methods := Conversion.Operations State

def convert (ops : Methods) (h : Memory) (v : V) : Option (Number × Memory) := do
  let (.normal (.primitive (.number x)),t) ← run ops symbol h (some .number) v | none
  return (x,t)

def hook (ops : Methods) : TypedArrayWrite.Primitive State := fun i s => do
  let (x,t) ← convert ops s.heap (.object i)
  return (.normal (.number x),t.extra.dest.state t)

def put (ops : Methods) (c : Layout) (h : Memory) (id : ObjectId)
    (i : Nat) (v : V) : Option (Outcome State Unit) := do
  guard (decide (id = c.id))
  let (x,g) ← convert ops h v
  let a ← g.extra.dest.paint c i (.number x)
  return (.normal (),saved g a i v)

variable {ops : Methods} {h g t : Memory} {v : V} {x : Number} {c : Layout}
  {i : Nat} {id : ObjectId} {rc : Objects.Completion Unit}

theorem converted (ok : convert ops h v = some (x,g)) :
    Converts ops symbol h (some .number) v (.normal (.primitive (.number x)),g) := by
  obtain ⟨⟨r,_⟩,step,rest⟩ := unpack ok
  cases r with
  | normal v =>
    cases v with
    | primitive d => cases d <;> cases rest; exact Conversion.Exotic.run_iff.mp step
    | _ => cases rest
  | _ => cases rest

theorem typed (num : TypedArrayWrite.isBig c.view.element = false)
    (ok : convert ops h v = some (x,g)) :
    TypedArrayWrite.convert (hook ops) c (h.extra.dest.state h) v =
      some (.normal (.number x),g.extra.dest.state g) := by
  apply TypedArrayWrite.convert_iff.mpr
  refine .scalar (d:=.number x) ?_ ?_
  · cases v with
    | object i =>
      change (convert ops h (.object i)).bind _ = _
      rw [ok];rfl
    | primitive d =>
      have p := Conversion.Exotic.run_iff.mpr (converted ok)
      change some (Objects.Completion.normal (Objects.Value.primitive d),h) = _ at p
      cases p
      rfl
    | symbol i => cases ok
  · rw [num];rfl

structure Committed (ops : Methods) (c : Layout) (h : Memory) (id : ObjectId)
    (i : Nat) (v : V) (rc : Objects.Completion Unit) (t : Memory) : Prop where
  target : id = c.id
  normal : rc = .normal ()
  effects : ∃ x g a, Converts ops symbol h (some .number) v (.normal (.primitive (.number x)),g) ∧
    Painted g.extra.dest c i (.number x) a ∧ t = saved g a i v ∧
    ∀ call : Calls State, TypedArrayWrite.setIndexed (hook ops) call c (h.extra.dest.state h)
      (indexKey i) v (.object id) = some (.normal true,a.state g)

theorem committed (num : TypedArrayWrite.isBig c.view.element = false)
    (ok : put ops c h id i v = some (rc,t)) : Committed ops c h id i v rc t := by
  obtain ⟨_,test,next⟩ := unpack ok
  have target := of_decide_eq_true (guarded test)
  subst id
  obtain ⟨⟨x,g⟩,convertOK,next⟩ := unpack next
  obtain ⟨a,write,last⟩ := unpack next
  cases last
  exact ⟨rfl,rfl,x,g,a,converted convertOK,painted write,rfl,
    (painted write).indexed (typed num convertOK)⟩

end JsProof.Test262.TypedStaticEdit
