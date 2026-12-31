import Test262SmClassHeritageGate

/-!
Check both independent prototype chains of classes with no heritage and null heritage. Each class method closure records the location written by its body and its home object. A derived declaration and expression both load the base prototype and install an overriding method on their own prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassHeritage
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held same endCheck dataFn dataFn_iff)
open SmSuperSpread (number cls method method_iff)
open SmClassPrototype (verify verify_iff)

open SmIntrinsicError (Ready Checked next)
open SmClassPrototype (Loop loop loop_iff)

def plain := TargetSuper.fresh TargetSuper.origin "basic" 0 initial
def declared := TargetSuper.fresh noParent "nullExtends" 0 plain
def examples := TargetSuper.fresh noParent "nullExtendsExpr" 0 declared
def basic := initial.nodes.length + 1
def classes := [plain.nodes.length+1,declared.nodes.length+1]

def nullCases (p : Program) : Option SmClassPrototype.World := do
  let h ← measure p.ordinary 0 examples basic
  loop (measure p.withNull 0) h classes

def NullCases (p : Program) (w : SmClassPrototype.World) :=
  ClassDefinition.Selected (gate false) plain (.primitive .null) (.normal noParent,plain) ∧
  ClassDefinition.Selected (gate false) declared (.primitive .null) (.normal noParent,declared) ∧
  Measured p.ordinary 0 examples basic examples ∧ Loop (Measured p.withNull 0) examples classes w

theorem nullCases_iff {p w} : nullCases p = some w ↔ NullCases p w := by
  constructor
  · intro ok
    obtain ⟨_,x,y⟩ := unpack ok
    have found := measure_iff.mp x
    cases found.same
    exact ⟨nullSelected _,nullSelected _,found,(loop_iff measure_iff).mp y⟩
  · rintro ⟨_,_,a,b⟩
    exact repack (measure_iff.mpr a) ((loop_iff measure_iff).mpr b)

structure ScriptMethod where
  shared : Bool
  name : String
  destination : String
  value : V

def methods (p : Program) : List ScriptMethod :=
  [⟨false,"method","baseMethodCalled",flag p.methods.method⟩,
   ⟨true,"staticMethod","staticMethodCalled",flag p.methods.staticMethod⟩,
   ⟨false,"override","overrideCalled",.primitive (.text p.methods.overrideValue)⟩]

def replacement (s : Text) : ScriptMethod := ⟨false,"override","overrideCalled",.primitive (.text s)⟩

-- The common metadata installer does not execute the method body.
-- The body below is its own closure, stored under the allocated identity.
def entry (m : ScriptMethod) : SmClassMembers.Entry := ⟨m.shared,.method,m.name,.empty⟩

structure Closure where
  id : Nat
  owner : Nat
  body : ScriptMethod

structure State where
  heap : Store
  closures : List Closure

def add (p : Nat) (s : State) (m : ScriptMethod) : Option State := do
  let r ← SmClassMembers.place p ⟨s.heap,[]⟩ (entry m)
  pure ⟨r.heap,⟨s.heap.nodes.length,(entry m).home p,m⟩::s.closures⟩

def Added (p : Nat) (s : State) (m : ScriptMethod) (r : State) :=
  let i := s.heap.nodes.length
  let f := entry m
  let c := f.home p
  let before := (f.allocate s.heap).2
  s.heap.node i = none ∧ before.node i = some (fn 1 m.name 0) ∧
    (∃ v, Objects.Properties.Applies .object before c (key m.name) (f.kind.request i)
      (.normal v,r.heap)) ∧ r.closures = ⟨i,c,m⟩::s.closures

theorem add_iff {p s m r} : add p s m = some r ↔ Added p s m r := by
  constructor
  · intro ok
    obtain ⟨_,place,done⟩ := unpack ok
    cases done
    have made := (entry m).fresh s.heap
    exact ⟨made.1,made.2.1,(SmClassMembers.place_iff.mp place).1,rfl⟩
  · rintro ⟨_,_,write,closures⟩
    let a := (entry m).allocate s.heap
    let u : SmClassMembers.State :=
      ⟨r.heap,[⟨a.1,(entry m).home p,entry m⟩]⟩
    have installed : SmClassMembers.Placed p ⟨s.heap,[]⟩ (entry m) u := ⟨write,rfl⟩
    exact repack (SmClassMembers.place_iff.mpr installed) (by
      change some (State.mk r.heap _) = _
      rw [← closures])

def populate (p : Nat) (s : State) : List ScriptMethod → Option State
  | [] => some s
  | m::ms => do populate p (← add p s m) ms

inductive Populated (p : Nat) : State → List ScriptMethod → State → Prop
  | nil : Populated p s [] s
  | cons : Added p s m t → Populated p t ms u → Populated p s (m::ms) u

theorem populate_iff {p s ms t} : populate p s ms = some t ↔ Populated p s ms t := by
  induction ms generalizing s with
  | nil =>
    constructor
    · intro ok;cases ok;exact .nil
    · intro ok;cases ok;rfl
  | cons m ms ih =>
    constructor
    · intro ok
      obtain ⟨_,head,tail⟩ := unpack ok
      exact .cons (add_iff.mp head) (ih.mp tail)
    · intro ok
      cases ok with
      | cons head tail => exact repack (add_iff.mpr head) (ih.mpr tail)

def makeChild (parent : Nat) (s : State) (name : String) (v : Text) : Option State := do
  let h ← SmSuperSpread.define parent s.heap name 0
  add s.heap.nodes.length ⟨h,s.closures⟩ (replacement v)

def Child (parent : Nat) (s : State) (name : String) (v : Text) (r : State) :=
  ∃ h, SmSuperSpread.Defined parent s.heap name 0 h ∧
    Added s.heap.nodes.length ⟨h,s.closures⟩ (replacement v) r

theorem child_iff {p s name v r} : makeChild p s name v = some r ↔ Child p s name v r := by
  constructor
  · intro ok
    obtain ⟨_,found,made⟩ := unpack ok
    exact ⟨_,SmSuperSpread.define_iff.mp found,add_iff.mp made⟩
  · rintro ⟨_,found,made⟩
    exact repack (SmSuperSpread.define_iff.mpr found) (add_iff.mpr made)

theorem Child.links {p s name v r} (ok : Child p s name v r) :
    TargetSuper.extendsFrom s.heap p (p-1) ∧
      ∃ h, h.node s.heap.nodes.length =
          some (TargetSuper.proto (some (p-1)) (s.heap.nodes.length+1)) ∧
        h.node (s.heap.nodes.length+1) =
          some (TargetSuper.constructor name 0 p s.heap.nodes.length) ∧
        Added s.heap.nodes.length ⟨h,s.closures⟩ (replacement v) r := by
  obtain ⟨h,hit,addition⟩ := ok
  obtain ⟨edge,proto,ctor⟩ := hit.links
  exact ⟨edge,h,proto,ctor,addition⟩

end JsProof.Test262.SmClassHeritage
