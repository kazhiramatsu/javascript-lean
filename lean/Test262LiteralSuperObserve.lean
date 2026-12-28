import Test262LiteralSuperRead

/-!
The child in the toString tests shadows the inherited intrinsic with null. Message construction in the generator case uses the pristine @@toPrimitive and @@toStringTag lookups. The projection reserves symbols 0 and 1 respectively for toStringTag and toPrimitive.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralSuper
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open GeneratorMeta (num str key ascii fn)
open LiteralMethod (Closure Registry fresh retrieve)
open GeneratorMeta (unpack repack)
open LiteralMethod (Probe)

def describe : Objects.Tagging.Operations Memory where
  realm := hooks.realm
  brands := ⟨fun _ _ => false,fun _ _ => .ordinary⟩
  slots := fun _ _ => {}
  get := fun h id k receiver => Objects.get noCalls h id k receiver h.nodes.length

def inspect (h : Store) (id : ObjectId) : Option (Text × Store) := do
  let (.primitive .undef,h) ← plain h id (.symbol 1) | none
  let (.object f,h) ← plain h id (key "toString") | none
  guard (f == builtin)
  let (.normal (.primitive (.text s)),t) ← Objects.Tagging.run describe h (.object id) | none
  guard t.extra.valid
  pure (s,t)

theorem inspected {h id s t} (ok : inspect h id = some (s,t)) :
    ∃ u v, plain h id (.symbol 1) = some (.undef,u) ∧
      plain u id (key "toString") = some (.object builtin,v) ∧
      Objects.Tagging.Describes describe v (.object id) (.normal (.primitive (.text s)),t) ∧
      t.extra.valid = true := by
  obtain ⟨⟨r,u⟩,first,step⟩ := unpack ok
  cases r with
  | primitive arg =>
    cases arg with
    | undef =>
      obtain ⟨⟨tag,v⟩,got,found⟩ := unpack step
      cases tag with
      | object f =>
        obtain ⟨_,same,done⟩ := unpack found
        obtain ⟨⟨res,w⟩,describes,last⟩ := unpack done
        have idEq := Nat.eq_of_beq_eq_true (GeneratorMeta.guarded same)
        subst f
        cases res with
        | normal val =>
          cases val with
          | primitive d =>
            cases d with
            | text a =>
              obtain ⟨_,valid,finish⟩ := unpack last
              cases finish
              exact ⟨_,_,first,got,Objects.Tagging.sound describes,GeneratorMeta.guarded valid⟩
            | _ => cases last
          | _ => cases last
        | _ => cases last
      | _ => cases found
    | _ => cases step
  | _ => cases step

structure Reading where
  heap : Store
  probes : List Probe
  message : Option Text := none

def shadowCase (strict gen param : Bool) : Option Reading := do
  let (home,h) := initial.allocate fresh
  let name := if gen then "foo" else "method"
  let target : Target := ⟨.value,param,false⟩
  let (_,h) ← install h name ⟨home,LiteralMethod.kind gen,strict,0,.inheritFrom target⟩
  let h ← assign h home (key "toString") (.primitive .null)
  let (v,t) ← callChild h home name []
  let (expected,u) ← plain t GeneratorMeta.objectProto (key "toString")
  let .primitive .null ← LiteralMethod.value u home (key "toString") | none
  pure ⟨u,[.same v expected],none⟩

def yielded (strict : Bool) (n x : Nat) (before after : Text) : Option Reading := do
  let p : Pair := {
    parentCode := .constant (num n), name := "g",kind := .generator,
    target := {op := .method,yields := true}}
  let (l,h) ← build strict p
  let (v,t) ← callChild h l.home p.name []
  let (s,u) ← inspect t l.home
  pure ⟨u,[.same v (num x)],some (before ++ s ++ after)⟩

def property (strict : Bool) (n : Nat) (setter : Bool) (code : Base) (rhs expected : V)
    (a b : Nat) : Option Reading := do
  let k := if setter then LiteralMethod.Kind.setter else .getter
  let arity := if setter then 1 else 0
  let p : Pair := {
    parentCode := code,parentName := "x",name := "x",parentKind := k,kind := k,
    parentArity := arity,arity := arity,initialSlot := some (num n),
    target := {op := if setter then .setter else .getter}}
  let (l,h) ← build strict p
  let (v,t) ← if setter then writeX h l.home rhs else readX h l.home
  let one := Probe.same v expected
  guard one.test
  let (self,t) ← plain t l.home (key "_x")
  let two := Probe.same self (num a)
  guard two.test
  let proto ← active t l.home
  let (base,t) ← plain t proto (key "_x")
  pure ⟨t,[one,two,.same base (num b)],none⟩

def methods (strict : Bool) (s : Text) (a : Nat) (x : Text) (b : Nat)
    (y : Text) (c : Nat) (z : Text) : Option Reading := do
  let p : Pair := {
    parentCode := .prefix s, parentArity := 1,arity := 1,target := {op := .method}}
  let (l,h) ← build strict p
  let (v,t) ← callChild h l.home p.name [num a]
  let one := Probe.same v (.primitive (.text x))
  guard one.test
  let (v,t) ← callParent t l.proto [num b]
  let two := Probe.same v (.primitive (.text y))
  guard two.test
  let proto ← active t l.home
  let (v,u) ← callParent t proto [num c]
  pure ⟨u,[one,two,.same v (.primitive (.text z))],none⟩

def evaluate (strict : Bool) : Program → Option Reading
  | .shadow gen param => shadowCase strict gen param
  | .yieldCall n x a b => yielded strict n x a b
  | .getX n s x a b => property strict n false (.getter s) .undef (.primitive (.text x)) a b
  | .setX n v x a b => property strict n true .setter (num v) (num x) a b
  | .call s a x b y c z => methods strict s a x b y c z

end JsProof.Test262.LiteralSuper
