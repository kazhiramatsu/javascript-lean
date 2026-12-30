import Test262SmSuperSelectRead

/-!
A derived construction forwards newTarget through two explicit super calls. The inherited f method performs Get on Base.prototype and then a separate Construct whose newTarget is the selected Base itself.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperSelect
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open Objects.Iteration

namespace New
open SmSuperHome (start plan putMethod creates Creates)
open SmSuperDispatch (invoke Invoked invoke_iff)

def classId : ClassName → Nat
  | .base => 12
  | .mid => 14
  | .derived => 17

def base := TargetSuper.fresh TargetSuper.origin "Base" 0 start
def initial := TargetSuper.fresh ⟨12,some 11⟩ "Mid" 0 base
def mid0 := TargetSuper.proto (some 11) 14
def home := putMethod mid0 "f" 15
def mid := stack base [home,TargetSuper.constructor "Mid" 0 12 13,fn 1 "f" 0]
def ready := TargetSuper.fresh ⟨14,some 13⟩ "Derived" 0 mid

-- Forward newTarget into the middle derived constructor. Its binding
-- record is private to this call, not the caller's incoming binding.
def through : TargetSuper.Build := fun h f args n =>
  match invoke (plan 12 f) .explicit args n ⟨h,none⟩ with
  | (.normal i,t) => some (i,t.heap)
  | _ => none
def outer := {plan 14 17 with construct:=through}
def first := enter ready 16
def last := enter first 11
def select := SuperRef.evaluate hooks 13 (constant (.object 18)) (constant (str "constructor"))
def allocate (h : Store) : Option (Nat × Store) := do
  let (.normal (.object f),t) ← select h | none
  guard (f = 12)
  TargetSuper.build TargetSuper.noBody t f [] f

structure Built : Prop where
  lower : TargetSuper.extendsFrom base 12 11
  define : SmSuperSpread.Defined 12 base "Mid" 0 initial
  method : Creates initial 13 mid0 "f" 0 mid
  upper : TargetSuper.extendsFrom mid 14 13
  defineDerived : SmSuperSpread.Defined 14 mid "Derived" 0 ready
  outerCall : Invoked outer .explicit [] 17 ⟨ready,none⟩ (.normal 18,⟨first,some 18⟩)
  innerCall : Invoked (plan 12 14) .explicit [] 17 ⟨ready,none⟩ (.normal 18,⟨first,some 18⟩)
  forwarded : FunctionNew.Base.Constructed deny FunctionNew.noop 0 17 ready.nodes.length
    ready (.normal (.object 18),first)
  original : first.node 18 = some (receiver 16)
  inherited : Finds first 18 "f" 15 3
  selected : select first = some (.normal (.object 12),first)
  constructed : allocate first = some (19,last)
  baseBody : FunctionNew.Base.Constructed deny FunctionNew.noop 0 12 first.nodes.length
    first (.normal (.object 19),last)
  fresh : first.node 19 = none
  distinct : last.node 18 = some (receiver 16) ∧ last.node 19 = some (receiver 11)
  ordinary : Finds last 18 "constructor" 17 2
  answer : Finds last 19 "constructor" 12 2

theorem built : Built :=
  ⟨TargetSuper.heritage rfl,⟨rfl,rfl⟩,creates rfl rfl rfl rfl,
    TargetSuper.heritage rfl,⟨rfl,rfl⟩,invoke_iff.mp rfl,invoke_iff.mp rfl,
    FunctionNew.Base.construct_iff.mp rfl,rfl,get_iff.mpr rfl,rfl,rfl,
    FunctionNew.Base.construct_iff.mp rfl,rfl,⟨rfl,rfl⟩,get_iff.mpr rfl,get_iff.mpr rfl⟩

def check (expected : ClassName) :=
  HarnessSelf.equal (.object 12) (.object (classId expected))

theorem check_iff {e} : check e = true ↔ Built ∧
    Finds last 19 "constructor" (classId e) 2 := by
  constructor
  · intro yes
    cases e <;> first | exact ⟨built,built.answer⟩ | cases yes
  · rintro ⟨b,found⟩
    have a := get_iff.mp b.answer
    have t := get_iff.mp found
    rw [a] at t
    cases e <;> first | rfl | cases t

end New

end JsProof.Test262.SmSuperSelect
