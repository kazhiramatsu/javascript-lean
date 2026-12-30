import Test262SmSuperBypassRead

/-!
Use the object-tag operation after resolving Object.prototype.toString. Check that the fresh ordinary receivers do not expose Symbol.toStringTag. One call uses a method on a prototype and the other a method directly on its object literal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperBypass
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
open SmSuperHome (Creates creates putMethod)

def text (s : Text) : V := .primitive (.text s)
def caller := FunctionNew.functionParent.put (key "call") (.data (.object 5) true false true)
def start := ((SmSuperAccess.start.setNode 1 caller).allocate (fn 1 "call" 1)).2

def tagging : Tagging.Operations Unit where
  realm := hooks.realm
  brands := ⟨fun _ _ => false,fun _ _ => .ordinary⟩
  slots _ _ := {}
  get h i k r := Objects.get deny h i k r 6

def tag := str "[object Object]"
def applyTag (h : Store) (f self : V) : Option (Outcome Unit V) :=
  match f with
  | .object 4 => Tagging.run tagging h self
  | _ => none

def viaSuper (home i : Nat) (computed : Bool) := SuperRef.call hooks home (constant (.object i))
    (constant (if computed then text (ascii "toString") else str "toString")) applyTag
def viaThis (i : Nat) : Expression Unit := fun h =>
  Objects.Compound.chain (Objects.get deny h i (key "toString") (.object i) 6)
    fun fn t => applyTag t fn (.object i)

structure Tagged (h : Store) (home recv : Nat) : Prop where
  intrinsic : Finds h 0 "toString" 4 1
  custom : Get deny h recv Tagging.tagKey (.object recv) 6 (.normal .undef,h)
  emits : Tagging.Describes tagging h (.object recv) (.normal tag,h)
  byName : viaSuper home recv false h = some (.normal tag,h)
  byComputed : viaSuper home recv true h = some (.normal tag,h)
  same : HarnessSelf.equal tag tag = true

namespace Plain

def proto := TargetSuper.proto (some 0) 7
def home := putMethod proto "test" 8
def init := TargetSuper.fresh TargetSuper.origin "toStringTest" 0 start
def ready := stack start [home,TargetSuper.constructor "toStringTest" 0 1 6,fn 1 "test" 0]
def made := enter ready 6
def foo (s : Text) := (receiver 6).put (key "foo") (.fresh (text s))
def updated (s : Text) := made.setNode 9 (foo s)
def body (s : Text) : FunctionNew.Base.Body Unit := fun i h => do
  let (.normal true,t) ← Objects.set deny h i (key "foo") (text s) (.object i) 4 | none
  pure (.normal .undef,t)
def literal (s : Text) :=
  stack (updated s) [SmSuperDelete.Named.literal "test" 11,fn 1 "test" 0]

structure Both (s : Text) : Prop where
  creates : Creates init 6 proto "test" 0 ready
  constructed : FunctionNew.Base.Constructed deny (body s) 0 7 1 ready
    (.normal (.object 9),updated s)
  own : Get deny (updated s) 9 (key "foo") (.object 9) 1 (.normal (text s),updated s)
  first : Finds (updated s) 9 "test" 8 2
  strict : Tagged (updated s) 6 9
  direct : viaThis 9 (updated s) = some (.normal tag,updated s)
  additional : SmSuperDelete.Named.Literal (updated s) (literal s) 10 "test" 0
  second : Finds (literal s) 10 "test" 11 1
  bound : ∀ mode, AsyncActivation.bindThis 0 mode (.explicit 10) = .object 10
  ordinary : Tagged (literal s) 10 10
  again : viaThis 10 (literal s) = some (.normal tag,literal s)

theorem both (s : Text) : Both s :=
  ⟨SmSuperHome.creates rfl rfl rfl rfl,FunctionNew.Base.construct_iff.mp rfl,
    get_iff.mpr rfl,get_iff.mpr rfl,
    ⟨get_iff.mpr rfl,get_iff.mpr rfl,Tagging.sound rfl,rfl,rfl,rfl⟩,rfl,
    SmSuperDelete.Named.creates _ _ _,get_iff.mpr rfl,fun _ => rfl,
    ⟨get_iff.mpr rfl,get_iff.mpr rfl,Tagging.sound rfl,rfl,rfl,rfl⟩,rfl⟩

end Plain

end JsProof.Test262.SmSuperBypass
