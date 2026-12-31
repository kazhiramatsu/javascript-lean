import Test262TemporalWallLimitBranch

/-!
Resolve the method, construct the exact operands and perform both copy conversions for compare. Round reads largestUnit first. Total cannot get as far as the unit field when relativeTo fails.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWallLimit
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalInvalid (Realm Live Site Caught)
open TemporalRelativeReject (Method Action)
open WallLimit (Policy Boundary)
variable {S : Type} {w t v z : World S} {x : Text} {i j fn : ObjectId}
variable {strict : Bool} {r : Realm} {a : Action}
variable {s : Site} {p : Program} {policy : Policy} {ignore : Bool}
open TemporalBuiltin (Resolved)
open TemporalInvalid (New Ready Invoked)

open TemporalRelativeReject (Home Operands ReadMethod Entered Access Constructed Second
  create prepared)
variable {m : Method} {unit : Text}

def ReadRelative (strict : Bool) (r : Realm) (fn : ObjectId) (a : Action)
    (i j : ObjectId) (x : Text) (w z : World S) :=
  let value := Value.primitive (.text x)
  ∃ id t u,
    Resolved strict w.heap r.root r.fn a.method.site.target ∧
    ReadMethod r a.method i w ∧
    id = w.heap.nodes.length ∧ t = w.push ((a.options value).object r fn) none ∧
    Entered r a.method i j id t u ∧ Access r u id a value x ∧
    Refusal r u x false .compatible z

theorem readRelative (strict : Bool) (home : Home r fn a w)
    (ops : Operands r w i j) (ok : a.checked = true)
    (text : a.form = .string) (bad : WallLimit.check false x = true) :
    ∃ z, ReadRelative strict r fn a i j x w z := by
  let value := Value.primitive (.text x)
  have method : ReadMethod r a.method i w := by
    intro proto
    have eq : a.method.site.family = .duration := by cases a.method <;> rfl
    exact TemporalInvalid.Ready.method (eq.symm ▸ ops.first.ready) home.live proto
  obtain ⟨_,node,_,wt⟩ := World.push_state w ((a.options value).object r fn) none
  obtain ⟨u,entered,tu⟩ := TemporalRelativeReject.entered a.method w.heap.nodes.length (ops.more wt)
  have hu := home.keep (World.append wt tu)
  have inspect : TemporalRelativeReject.Inspect r u x a.form value := by rw [text]; rfl
  have reads := TemporalRelativeReject.access hu ok (tu.2 _ _ node).1 inspect
  obtain ⟨z,err⟩ := refuse hu.live bad .compatible
  exact ⟨_,_,_,_,home.live.resolved strict,method,rfl,rfl,entered,reads,err⟩

def Relative (strict : Bool) (r : Realm) (fn : ObjectId) (w : World S)
    (a : Action) (first : Input) (second : Option Input) (x : Text) (z : World S) :=
  ∃ i j t u, (a.method = .compare → Resolved strict w.heap r.root r.fn a.method.site.target) ∧
    Constructed strict r w first i t ∧ Second strict r t i second j u ∧
    Operands r u i j ∧ ReadRelative strict r fn a i j x u z

theorem relativeRun {first : Input} {second : Option Input}
    (strict : Bool) (home : Home r fn a w)
    (ok : prepared first = true) (other : partner a.method second = true)
    (unit : a.checked = true) (string : a.form = .string)
    (bad : WallLimit.check false x = true) :
    ∃ z, Relative strict r fn w a first second x z := by
  obtain ⟨i,t,made,obj,wt⟩ := create strict home ok
  cases second with
  | none =>
    have pair : Operands r t i i := ⟨obj,obj⟩
    obtain ⟨z,done⟩ := readRelative strict (home.keep wt) pair unit string bad
    exact ⟨_,_,_,_,_,fun _ => home.live.resolved strict,made,⟨rfl,rfl⟩,pair,done⟩
  | some y =>
    have enough : prepared y = true := by cases e : a.method <;> rw [e] at other <;> first | exact other | cases other
    obtain ⟨j,u,made2,peer,tu⟩ := create strict (home.keep wt) enough
    have pair : Operands r u i j := ⟨obj.more tu,peer⟩
    have diff : j ≠ i := by
      intro same
      obtain ⟨_,_,_,created,_⟩ := made2.2.2
      obtain ⟨_,_,_,_,node⟩ := obj.ready
      rw [← same,created.2.2.1] at node
      cases node
    obtain ⟨z,done⟩ := readRelative strict ((home.keep wt).keep tu) pair unit string bad
    exact ⟨_,_,_,_,_,fun _ => home.live.resolved strict,made,⟨made2,diff⟩,pair,done⟩

end JsProof.Test262.TemporalWallLimit
