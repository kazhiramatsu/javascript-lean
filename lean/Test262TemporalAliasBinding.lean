import Test262TemporalAliasCompare

/-!
A Script-level var is a writable object property. The lexical
receiver stays immutable across callbacks. The result in the second
assignment may refer to the same family, but it has a fresh identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalAlias
open Objects Objects.Temporal Objects.Temporal.Alias
open Values (Text)
open Objects.TopLevel
open GeneratorMeta (key)

def resultKey := key "result"
def receiverKey := key "instance"

def ResultBindings (strict : Bool) (g : Object) (i j : ObjectId) :=
  let mode := Goal.script strict
  ∃ a b c : Env,
    (Env.mk g []).declare mode resultKey .variable = some a ∧
    a.read mode resultKey = some .undef ∧
    a.assign mode resultKey (.object i) = some b ∧
    b.read mode resultKey = some (.object i) ∧
    b.assign mode resultKey (.object j) = some c ∧
    c.read mode resultKey = some (.object j) ∧
    c.target.own resultKey = some (varProperty (.object j))

def write (o : Object) (v : Objects.Value) : Env := ⟨o.put resultKey (varProperty v),[]⟩

theorem updated (s : Bool) (o : Object) (v next : Objects.Value) :
    (write o v).read (.script s) resultKey = some v ∧
    (write o v).assign (.script s) resultKey next = some (write (write o v).target next) := by
  simp only [Env.read,Env.assign,write,find,Object.own_put,varProperty]
  exact ⟨trivial,trivial⟩

theorem bound (s : Bool) (g : Object) (fresh : g.own resultKey = none) (ext : g.extensible)
    (i j : ObjectId) : ResultBindings s g i j := by
  let a := write g .undef
  let b := write a.target (.object i)
  let c := write b.target (.object j)
  obtain ⟨x,y⟩ := updated s g .undef (.object i)
  obtain ⟨u,v⟩ := updated s a.target (.object i) (.object j)
  refine ⟨a,b,c,?_,x,y,u,v,(updated s b.target (.object j) .undef).1,Object.own_put _ _ _⟩
  rw [Env.declare]
  simp only [find,Option.isSome_none, Bool.false_eq_true,ite_false,fresh,ext]
  rfl

def Receiver (s : Bool) (g : Object) (i : ObjectId) :=
  ∃ a b : Env,
    (Env.mk g []).declare (.script s) receiverKey .constant = some a ∧
    a.read (.script s) receiverKey = none ∧
    a.initialize receiverKey (.object i) = some b ∧
    b.read (.script s) receiverKey = some (.object i) ∧
    b.target = g ∧ ∀ v, b.assign (.script s) receiverKey v = none

theorem receiver (s : Bool) (g : Object) (i : ObjectId) : Receiver s g i :=
  ⟨_,_,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩

end JsProof.Test262.TemporalAlias
