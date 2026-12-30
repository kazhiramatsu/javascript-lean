import ObjectIntlTagOrderLiteral
import ObjectArrayDenseEffects

/-!
Object.getOwnPropertyNames followed by forEach. Derive callback order
from actual own keys. Require an execution proof for each callback on
any current heap that still contains the literal and preserve all
existing heap cells as the callback body allocates new ones.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TagBase
open Values (Text)
open Enumerate (Fields Created Visible namesOf)
open ArrayCallback.Dense (buffer events request)
open ArrayCallback.Dense.Effects (Body TrailFor args Keeps)
open Locales (text)

def names (xs : Fields) : List Value := xs.map (fun x => text x.1)

theorem projection (xs : Fields) :
    (namesOf xs).filterMap Enumerate.onlyNames = names xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (_::_).filterMap Enumerate.onlyNames = text x.1 :: names xs
    rw [List.filterMap_cons]
    exact congrArg (text x.1 :: ·) ih

variable {S : Type} {h t : Heap S} {i fn : ObjectId}
  {f : Arrays.Factory S} {xs : Fields} {o : Object} {body : Body S}

def Acts (body : Body S) (i fn : ObjectId) (o : Object) (xs : Fields) :=
  ∀ (x : Text × Value), x ∈ xs → ∀ (h : Heap S), h.node i = some o →
    ∀ j k, ∃ t, body h (args j fn k (text x.1)) = some (.normal .undef,t) ∧ Keeps h t

theorem trail (act : Acts body i fn o xs) (node : h.node i = some o) (j k : Nat) :
    ∃ t, TrailFor body j fn k (names xs) h t := by
  induction xs generalizing h k with
  | nil => exact ⟨h,.done⟩
  | cons x xs ih =>
    obtain ⟨u,ran,preserved⟩ := act x (.head _) h node j k
    obtain ⟨t,more⟩ := ih (fun y mem => act y (.tail _ mem)) (preserved node) (k+1)
    exact ⟨_,.step ran preserved more⟩

structure Enumerated (call : Calls S) (f : Arrays.Factory S) (body : Body S) (i fn : Nat)
    (xs : Fields) (h t : Heap S) : Prop where
  run : ∃ j u,
    Enumerate.Enumerates (Enumerate.ordinary f call Assign.noBox) h .names (.object i)
      ⟨.normal j,u,[.effect (.keys i (.normal (namesOf xs))),.array (names xs) j]⟩ ∧
    Created f h (names xs) j u ∧
    TrailFor body j fn 0 (names xs) u t ∧
    ArrayCallback.Executes (ArrayCallback.Dense.Effects.ops call fn body) u (request j fn)
      ⟨.normal .undef,t,events j fn 0 (names xs)⟩
  keeps : Keeps h t

theorem enumerated (call : Calls S) (f : Arrays.Factory S)
    (atTable : h.node i = some o) (order : o.ownKeys = namesOf xs)
    (fits : xs.length ≤ Arrays.maxLength) (steps : Acts body i fn o xs) :
    ∃ t, Enumerated call f body i fn xs h t := by
  have small : (names xs).length ≤ Arrays.maxLength := by
    rw [names,List.length_map];exact fits
  obtain ⟨j,u,build⟩ := Enumerate.create_small f h small
  have made := Enumerate.created build
  obtain ⟨t,loop⟩ := trail steps (made.preserves atTable) j 0
  obtain ⟨obj,atNames,literal⟩ := made.shape
  rw [Arrays.literal,List.length_map,ite_eq_left small] at literal
  cases literal
  refine ⟨t,⟨⟨j,u,Enumerate.run_iff.mp ?_,made,loop,
    ArrayCallback.Dense.Effects.executes call (proto:=f.prototype) atNames small loop⟩,
    fun hit => loop.keeps (made.preserves hit)⟩⟩
  rw [Enumerate.names atTable,order,projection,Enumerate.observed,build]
  rfl

end JsProof.Objects.Intl.TagBase
