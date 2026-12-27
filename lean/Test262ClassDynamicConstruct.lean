import Test262ClassDynamicShape

/-!
The default derived constructor forwards the supplied argument list
and NewTarget. The explicit empty super call forwards an empty list. A
separate empty derived constructor falls through without a this binding,
so construction throws ReferenceError before the positive control.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassDynamic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open GeneratorMeta (Probe)

def Program.explicit (p : Program) :=
  match p.test with
  | .instanceOf => true
  | _ => false

def Program.mode (p : Program) : ClassDefault.Forward :=
  if p.explicit then .literal [] else .default

def Program.values (p : Program) := p.args.map fun x => Value.primitive (.text x)

def Program.before (p : Program) : Option World := do
  if !p.explicit then return realm p.family
  guard (decide (p.family = .generator ∧ p.name = "GFn2" ∧ p.args = []))
  let first ← define .generator "GFn1" (realm .generator)
  guard (decide (Classes.Derived.finish none .normal = .exception .uninitialized))
  return first.heap

def Before (p : Program) (h : World) : Prop :=
  if !p.explicit then h = realm p.family
  else p.family = .generator ∧ p.name = "GFn2" ∧ p.args = [] ∧
    ∃ first, Defined .generator "GFn1" (realm .generator) first ∧
      Classes.Derived.finish none .normal = .exception .uninitialized ∧ h = first.heap

theorem unbound (s : Classes.Store) :
    Classes.Derived.finish none .normal = .exception .uninitialized ∧
    Classes.Derived.Why.uninitialized.kind s = some .reference := ⟨rfl,rfl⟩

def Program.builtin (p : Program) (code : Code) : ClassDefault.Build :=
  fun h args target => do
    guard (decide (args = p.values))
    create p.family code h target

def Program.make (p : Program) (b : Base) (code : Code) :=
  ClassDefault.derived b.cls.ctor p.family.ctor (p.builtin code) p.mode
    b.heap p.values b.cls.ctor

structure Result where
  fn : ObjectId
  heap : World
  code : Code

def Program.construct (p : Program) : Option Result := do
  let h ← p.before
  let b ← define p.family p.name h
  let code ← Inner.parse p.family p.args
  let (fn,w) ← p.make b code
  return ⟨fn,w,code⟩

def Constructed (p : Program) (r : Result) :=
  ∃ h b, Before p h ∧ Defined p.family p.name h b ∧
    Inner.Parsed p.family p.args r.code ∧
    ClassDefault.Delivered b.cls.ctor p.family.ctor (p.builtin r.code) p.mode b.heap
      p.values b.cls.ctor r.fn r.heap

variable {p : Program} {r : Result} {h : World}

theorem before_iff : p.before = some h ↔ Before p h := by
  unfold Program.before Before
  by_cases mode : (!p.explicit) = true
  · rw [ite_eq_left mode,ite_eq_left mode]
    exact ⟨fun ok => (Option.some.inj ok).symm,fun ok => congrArg some (Eq.symm ok)⟩
  rw [ite_eq_right mode,ite_eq_right mode]
  constructor
  · intro ok
    obtain ⟨_,good,ok⟩ := unpack ok
    obtain ⟨_,first,ok⟩ := unpack ok
    obtain ⟨_,threw,done⟩ := unpack ok
    cases done
    obtain ⟨gen,name,args⟩ := of_decide_eq_true (guarded good)
    exact ⟨gen,name,args,_,defined_iff.mp first,of_decide_eq_true (guarded threw),rfl⟩
  · rintro ⟨gen,name,args,_,made,_,rfl⟩
    exact repack (x := ()) (by rw [decide_eq_true (show p.family = .generator ∧
      p.name = "GFn2" ∧ p.args = [] from ⟨gen,name,args⟩)];rfl)
      (repack (defined_iff.mpr made) (repack (x := ()) rfl rfl))

theorem constructed_iff : p.construct = some r ↔ Constructed p r := by
  constructor
  · intro ok
    obtain ⟨_,prior,ok⟩ := unpack ok
    obtain ⟨_,made,ok⟩ := unpack ok
    obtain ⟨_,compile,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,created,done⟩ := unpack ok
    cases done
    exact ⟨_,_,before_iff.mp prior,defined_iff.mp made,Inner.parse_iff.mp compile,
      ClassDefault.delivered_iff.mp created⟩
  · rintro ⟨_,_,prior,made,compile,created⟩
    cases r
    exact repack (before_iff.mpr prior) (repack (defined_iff.mpr made)
      (repack (Inner.parse_iff.mpr compile)
        (repack (ClassDefault.delivered_iff.mpr created) rfl)))

theorem Constructed.new_target (ok : Constructed p r) :
    ∃ h b, Defined p.family p.name h b ∧ p.mode.project p.values = some p.values ∧
      Created p.family r.code b.heap b.cls.ctor r.fn r.heap ∧
      Metadata p.family r.code b.cls.prototype r.fn r.heap := by
  obtain ⟨_,b,_,defined,_,_,_,project,base⟩ := ok
  obtain ⟨_,same,created⟩ := unpack base
  rw [of_decide_eq_true (guarded same)] at project
  exact ⟨_,_,defined,project,create_iff.mp created,(create_iff.mp created).metadata defined⟩
end JsProof.Test262.ClassDynamic
