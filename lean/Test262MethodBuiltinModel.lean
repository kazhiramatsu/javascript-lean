import Test262MethodBuiltinRun
import Test262GeneratorMetaRealm

/-!
A fresh ordinary global, Function.prototype, and the method's exact
owner route witness the hypotheses. The projection stores the relevant
intrinsic descriptors. It omits properties that cannot be read by this
grammar. A Script var is present exactly when the alias is supplied.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.MethodBuiltin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii)
open TemporalBuiltin (Target Paths Parents ValueSlot PrototypeSlot)
open IntrinsicOwn (HasSlot slot Reads Published)
open IntrinsicType (Callability)
open TopLevel (Env)

namespace Example

def parents : Parents := ⟨0,1⟩
def gl := 4
def methodId := 7
def functionId := 2
def ownerId := 5
def datePrototype := 6

def binding (x : String) (i : ObjectId) :=
  (key x,Descriptor.data (.object i) true false true)

def global (s : Site) (alias : Bool) : Object :=
  let o : Object := {prototype:=some 0,properties:=[
    binding "Function" functionId,binding s.owner ownerId]}
  if alias then o.put aliasKey (slot .undef) else o

def fn := GeneratorMeta.fn 1 "Function" 1 [GeneratorMeta.link 1 false]
def member (s : Site) := binding s.name methodId

def owner (s : Site) : Object :=
  match s with
  | .toJSON => GeneratorMeta.fn 1 "Date" 7 [GeneratorMeta.link datePrototype false]
  | .fromAsync => GeneratorMeta.fn 1 "Array" 1 [member s]
  | _ => {prototype:=some 0,properties:=[member s]}

def proto (s : Site) : Object :=
  if s.proto then {prototype:=some 0,properties:=[member s]} else {}

def subject (s : Site) := GeneratorMeta.fn 1 s.name s.arity

def heap (s : Site) (alias : Bool) : Heap Unit :=
  ⟨[{},GeneratorMeta.fn 0 "" 0,fn,{},global s alias,owner s,proto s,subject s],()⟩

def calls (s : Site) (i : ObjectId) :=
  i == methodId || i == parents.function || i == functionId || (i == ownerId && s.owner != "JSON")

theorem paths (s : Site) (alias : Bool) : Paths (heap s alias) gl methodId s.target := by
  cases s <;> cases alias
  all_goals
    first
    | exact .member (j:=ownerId) (u:=datePrototype) ⟨_,rfl,rfl⟩ ⟨_,rfl,rfl⟩ ⟨_,rfl,rfl⟩
    | exact .method (j:=ownerId) ⟨_,rfl,rfl⟩ ⟨_,rfl,rfl⟩

theorem live (s : Site) (alias : Bool) :
    Live (heap s alias) (calls s) parents gl methodId s := by
  refine ⟨⟨paths s alias,⟨{},GeneratorMeta.fn 0 "" 0,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    by decide,rfl,subject s,rfl,rfl,rfl,rfl,rfl⟩,?_,by decide⟩
  cases alias <;> exact ⟨functionId,⟨global s _,rfl,rfl⟩,⟨fn,rfl,rfl⟩⟩

theorem declared (p : Program) : Declared (heap p.site p.alias) gl p := by
  intro alias
  rw [alias]
  exact ⟨global p.site true,rfl,Object.own_put ..⟩

theorem fresh (s : Site) : (global s false).own aliasKey = none := by
  cases s <;> rfl

theorem declared_script (s : Site) (strict : Bool) :
    (Env.mk (global s false) []).declare (.script strict) aliasKey .variable =
      some (Env.mk (global s true) []) :=
  TopLevel.declare_script (env:=⟨global s false,[]⟩) rfl (fresh s) rfl strict

end Example

theorem realized {modern strict p} (ok : Verified modern strict p) :
    ∃ h t : Heap Unit, ∃ calls ids gl i, Live h calls ids gl i p.site ∧ Declared h gl p ∧
      Executed strict h t calls ids gl i p := by
  have live := Example.live p.site p.alias
  have d := Example.declared p
  obtain ⟨t,exec⟩ := ok.2.2 _ _ _ _ _ _ live d
  exact ⟨_,t,_,_,_,_,live,d,exec⟩
end JsProof.Test262.MethodBuiltin
