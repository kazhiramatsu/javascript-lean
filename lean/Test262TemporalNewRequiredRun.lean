import ObjectTemporalNewRequiredGate
import Test262TemporalTypesError

/-!
Resolve the actual constructor through the Temporal namespace, check
the primitive operands and witness a fresh TypeError with the matching
realm constructor. No payload is installed on that error object.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalNewRequired
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalInvalid (Realm Site)
open TemporalTypes (TypeErrorInfo Global)
open TemporalLex (take word arrow family Reader)
open Objects.Temporal.NewRequired (Stops rejected)

abbrev Program := Input

def target (f : Family) : TemporalBuiltin.Target := .ctor f.name

def check (p : Program) := (target p.family).admitted && p.args.all Literal.safe

def site (f : Family) : Site := ⟨f,.fromString⟩

def Home (r : Realm) (e : TypeErrorInfo) (f : Family) (w : World S) :=
  Global r e (site f) w ∧ r.calls r.ctor = true

variable {S : Type} {r : Realm} {e : TypeErrorInfo} {p : Program} {w : World S} {strict : Bool}

structure Executed (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : Program)
    (w t : World S) : Prop where
  registered : (target p.family).Listed
  reference : TemporalBuiltin.Resolved strict w.heap r.root r.ctor (target p.family)
  arguments : ∀ a, a ∈ p.args → a.Exact
  callable : r.calls r.ctor = true
  call : Stops p.family none (p.args.map Literal.value) w
  caught : TemporalTypes.Caught r e w t .type
  frame : w.extendsHeap t

def Verified (strict : Bool) (p : Program) :=
  ∀ {S : Type} {r : Realm} {e : TypeErrorInfo} {w : World S},
    Home r e p.family w → ∃ t, Executed strict r e p w t

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  intro S r e w h
  obtain ⟨registered,safe⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨t,thrown,ext⟩ := TemporalTypes.caught h.1 .type
  exact ⟨t,TemporalBuiltin.listed registered,TemporalBuiltin.resolved strict (.ctor h.1.site.first),
    TemporalConstruct.exact_args safe,h.2,rejected _ _ _,thrown,ext⟩

open TemporalInvalid.Example (realm box)

def world (f : Family) : World Unit :=
  ⟨⟨[box f.name 3,{}, {},TemporalInvalid.Example.ctor (site f),{}, {},box "constructor" 7,{},
     box "constructor" 9,{}],()⟩,fun _ => none,0⟩

theorem possible (f : Family) : Home realm ⟨8,9⟩ f (world f) :=
  ⟨⟨⟨⟨box _ _,rfl,Object.own_put _ _ _⟩,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,rfl,
      ⟨box _ _,rfl,Object.own_put _ _ _⟩⟩,
      ⟨box _ _,rfl,Object.own_put _ _ _⟩,by decide⟩,rfl⟩

theorem realized (v : Verified strict p) :
    ∃ t, Executed strict realm ⟨8,9⟩ p (world p.family) t :=
  v (possible _)

end JsProof.Test262.TemporalNewRequired
