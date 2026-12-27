import Test262ClassShapeRead
import Test262ClassStaticSetup

/-!
Computed names use the ordinary ToPropertyKey path. Methods receive
fresh function identities and a home object. Accessors use partial
descriptor requests to preserve an existing opposite accessor.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassShape
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)
open ClassStatic (blank)
open Classes.Restricted (RestrictedKey)

structure Function where
  id : ObjectId
  home : ObjectId
  kind : ClassStatic.Kind
  code : Code

structure Installing where
  heap : World
  functions : List Function := []

def Name.value : Name → V
  | .fixed x => str x
  | .index n => num n

def Name.resolve (name : Name) (h : World) : Option (Key × World) := do
  let (.normal k,t) ← plain.toKey h name.value | none
  return (k,t)

def Member.home (e : Member) (cls : Layout) := if e.shared then cls.ctor else cls.prototype

def Member.prepare (e : Member) (cls : Layout) (h : World) : Function × World :=
  let (id,t) := e.kind.allocate h
  (⟨id,e.home cls,e.kind,e.code⟩,t)

def place (cls : Layout) (s : Installing) (e : Member) : Option Installing := do
  let (k,t) ← e.name.resolve s.heap
  let (fn,u) := e.prepare cls t
  let (.normal _,w) ← Properties.applyOne .object u (e.home cls) k (e.kind.request fn.id) | none
  return ⟨w,fn::s.functions⟩

def Placed (cls : Layout) (s : Installing) (e : Member) (r : Installing) :=
  ∃ k t v, plain.toKey s.heap e.name.value = some (.normal k,t) ∧
    let pair := e.prepare cls t
    Properties.Applies .object pair.2 (e.home cls) k (e.kind.request pair.1.id)
        (.normal v,r.heap) ∧ pair.1::s.functions = r.functions

def install (cls : Layout) (s : Installing) : List Member → Option Installing
  | [] => some s
  | e::es => do install cls (← place cls s e) es

inductive Installed (cls : Layout) : Installing → List Member → Installing → Prop where
  | nil : Installed cls s [] s
  | next : Placed cls s e r → Installed cls r es z → Installed cls s (e::es) z

variable {cls : Layout} {s r : Installing} {e : Member} {es : List Member}

theorem resolve_iff {a : Name} {h t : World} {k : Key} :
    a.resolve h = some (k,t) ↔ plain.toKey h a.value = some (.normal k,t) := by
  constructor
  · intro ok
    obtain ⟨⟨out,_⟩,ran,done⟩ := unpack ok
    cases out <;> cases done
    exact ran
  · intro ok
    exact repack ok rfl

theorem place_iff : place cls s e = some r ↔ Placed cls s e r := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,key,ok⟩ := unpack ok
    obtain ⟨⟨out,_⟩,installed,done⟩ := unpack ok
    cases out <;> cases done
    exact ⟨_,_,_,resolve_iff.mp key,Properties.applyOne_iff.mp installed,rfl⟩
  · rintro ⟨_,_,_,key,installed,funcs⟩
    refine repack (resolve_iff.mpr key) (repack (Properties.applyOne_iff.mpr installed) ?_)
    cases r
    cases funcs
    rfl

theorem install_iff : install cls s es = some r ↔ Installed cls s es r := by
  constructor
  · induction es generalizing s with
    | nil => intro ok;cases ok;exact .nil
    | cons e es ih =>
      intro ok
      obtain ⟨_,first,rest⟩ := unpack ok
      exact .next (place_iff.mp first) (ih rest)
  · intro ok
    induction ok with
    | nil => rfl
    | next step _ ih => exact repack (place_iff.mpr step) ih

theorem Placed.installs (p : Placed cls s e r) :
    ∃ fn, fn.home = e.home cls ∧ fn.kind = e.kind ∧ fn.code = e.code ∧
      r.functions = fn::s.functions := by
  obtain ⟨_,_,_,_,_,names⟩ := p
  exact ⟨_,rfl,rfl,rfl,names.symm⟩

theorem Installed.count (ok : Installed cls s es r) :
    r.functions.length = s.functions.length + es.length := by
  induction ok with
  | nil => rfl
  | next placed _ ih =>
    obtain ⟨_,_,_,_,eq⟩ := placed.installs
    rw [ih,eq,List.length_cons,List.length_cons,Nat.succ_add,Nat.add_succ]
end JsProof.Test262.ClassShape
