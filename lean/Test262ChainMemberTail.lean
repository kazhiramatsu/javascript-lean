import Test262ChainMemberClasses

/-!
All A and B method calls operate on one hierarchy. The same derived receiver is retained across dot, computed and missing SuperProperty probes. The constructor metadata access reads C, while the last expression reads the allocated D instance after an ordinary Set.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainMember
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)
open Values (Datum Text Number)
open GeneratorMeta (unpack repack)
open Objects (Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open ChainFlow (Ops Place Link Action load step perform run Runs run_iff)
open ObjectBox (Brand)
open ChainCall (Memory Store)

namespace Heritage
open ObjectBox (World State)
open ClassDefault (newClass base Creates)

structure Expected where
  dot : Datum
  computed : Datum
  missing : Datum
  base : Datum
  target : Datum
  input : Nat
  result : Datum
  deriving Lean.ToExpr

def observe (d : Datum) (test : Option (Outcome State V)) : Option World := do
  let (.normal (.primitive v),t) ← test | none
  guard (Harness.same d v = true)
  pure t

theorem observe_iff {d test t} :
    observe d test = some t ↔ test = some (.normal (.primitive d),t) := by
  constructor
  · intro ok
    obtain ⟨⟨c,w⟩,ran,ok⟩ := unpack ok
    cases c with
    | normal v =>
      cases v with
      | primitive x =>
        obtain ⟨_,g,done⟩ := unpack ok
        cases done
        cases (Harness.same_iff _ _).mp (allowed g)
        exact ran
      | _ => cases ok
    | _ => cases ok
  · exact fun ok => repack ok (repack (permit ((Harness.same_iff _ _).mpr rfl)) rfl)

def calledAt (g : Hierarchy) (s : Site) (h : World) (i : ObjectId) (d : Datum) (t : World) :=
  Runs (ChainReceiver.ops (body g s)) h (.property (.object i) (str s.name) (.object i))
    [.next false (.apply ())] (.normal (.primitive d),t)

def hierarchy (h : World) (e : Expected) : Option World := do
  let (g,h) ← setup h
  let (sub,h) ← g.create.build h [] g.child.ctor
  let h ← observe e.dot (invoke g .dot h sub)
  let h ← observe e.computed (invoke g .computed h sub)
  let h ← observe e.missing (invoke g .absent h sub)
  let (i,h) ← base .empty h [] g.parent.ctor
  observe e.base (invoke g .base h i)

def Inspected (h : World) (e : Expected) (t : World) :=
  ∃ g h₀ sub h₁ h₂ h₃ h₄ i h₅, setup h = some (g,h₀) ∧
    Creates h₀ g.create [] g.child.ctor sub h₁ ∧
    Creates h₀ (.base g.parent .empty) [] g.child.ctor sub h₁ ∧
    calledAt g .dot h₁ sub e.dot h₂ ∧ calledAt g .computed h₂ sub e.computed h₃ ∧
    calledAt g .absent h₃ sub e.missing h₄ ∧
    ClassDefault.Built .empty h₄ [] g.parent.ctor i h₅ ∧
    calledAt g .base h₅ i e.base t

theorem hierarchy_iff {h e t} : hierarchy h e = some t ↔ Inspected h e t := by
  constructor
  · intro ok
    obtain ⟨⟨g,u⟩,declared,ok⟩ := unpack ok
    obtain ⟨⟨sub,w⟩,built,ok⟩ := unpack ok
    obtain ⟨_,a,ok⟩ := unpack ok
    obtain ⟨_,b,ok⟩ := unpack ok
    obtain ⟨_,c,ok⟩ := unpack ok
    obtain ⟨⟨i,z⟩,parent,last⟩ := unpack ok
    obtain ⟨child,also⟩ := forwarding (g := g) built
    exact ⟨g,u,sub,w,_,_,_,i,z,declared,child,also,run_iff.mp (observe_iff.mp a),
      run_iff.mp (observe_iff.mp b),run_iff.mp (observe_iff.mp c),ClassDefault.built_iff.mp parent,
      run_iff.mp (observe_iff.mp last)⟩
  · rintro ⟨g,_,_,_,_,_,_,_,_,declared,built,_,a,b,c,parent,last⟩
    exact repack declared (repack (ClassDefault.creates_iff.mpr built)
      (repack (observe_iff.mpr (run_iff.mpr a)) (repack (observe_iff.mpr (run_iff.mpr b))
       (repack (observe_iff.mpr (run_iff.mpr c)) (repack (ClassDefault.built_iff.mpr parent)
        (observe_iff.mpr (run_iff.mpr last)))))))

def property (h : World) (id : ObjectId) :=
  run (ChainReceiver.ops fun _ _ _ => none) h (.value (.object id))
    [.next true (.index (str "a"))]

def final (h : World) (e : Expected) : Option World := do
  let (c,t) ← newClass h "C" 0 none
  let (_,u) ← base .empty t [] c.ctor
  let w ← observe e.target (property u c.ctor)
  let (d,x) ← newClass w "D" 1 none
  let (i,y) ← base (.field "a") x [num e.input] d.ctor
  observe e.result (property y i)

def Final (h : World) (e : Expected) (z : World) :=
  ∃ c t self u w d x i y, newClass h "C" 0 none = some (c,t) ∧
    ClassDefault.Built .empty t [] c.ctor self u ∧
    property u c.ctor = some (.normal (.primitive e.target),w) ∧
    newClass w "D" 1 none = some (d,x) ∧
    ClassDefault.Built (.field "a") x [num e.input] d.ctor i y ∧
    property y i = some (.normal (.primitive e.result),z)

theorem final_iff {h e t} : final h e = some t ↔ Final h e t := by
  constructor
  · intro ok
    obtain ⟨⟨c,_⟩,declared,ok⟩ := unpack ok
    obtain ⟨⟨i,_⟩,made,ok⟩ := unpack ok
    obtain ⟨_,target,ok⟩ := unpack ok
    obtain ⟨⟨d,_⟩,decl,ok⟩ := unpack ok
    obtain ⟨⟨j,_⟩,created,actual⟩ := unpack ok
    exact ⟨c,_,i,_,_,d,_,j,_,declared,ClassDefault.built_iff.mp made,
      observe_iff.mp target,decl,ClassDefault.built_iff.mp created,observe_iff.mp actual⟩
  · rintro ⟨_,_,_,_,_,_,_,_,_,declared,made,target,decl,created,actual⟩
    exact repack declared (repack (ClassDefault.built_iff.mpr made)
      (repack (observe_iff.mpr target) (repack decl
      (repack (ClassDefault.built_iff.mpr created) (observe_iff.mpr actual)))))

theorem field_written {h n target i y}
    (made : ClassDefault.Built (.field "a") h [num n] target i y) :
    ∃ p u, Objects.Get CompoundAccess.plain.calls h target (key "prototype")
      (.object target) h.nodes.length (.normal (.object p),u) ∧
      u.node i = none ∧
      Objects.Set CompoundAccess.plain.calls (u.allocate {prototype := some p}).2 i
        (key "a") (num n) (.object i) (u.allocate {prototype := some p}).2.nodes.length
        (.normal true,y) := by
  obtain ⟨p,u,read,run⟩ := made
  obtain ⟨_,updated,done⟩ := unpack run
  cases done
  exact ⟨p,u,read,u.allocate_fresh {prototype := some p},ClassDefault.field_iff.mp updated⟩

end Heritage

end JsProof.Test262.ChainMember
