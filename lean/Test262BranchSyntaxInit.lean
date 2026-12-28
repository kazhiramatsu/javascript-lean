import Test262ValueChoice
import Test262CompoundStep
import ObjectRules
import Test262Reflexivity

/-!
A classic for initializer may contain an in expression in the true arm of a conditional. The initialization runs once before the first false loop test. Both branches update their own captured global count.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BranchSyntax
open Values (Tree Datum Text Number)
open GeneratorMeta (V num ascii flag key str unpack repack)
open Objects (Heap Outcome Object ObjectId)
open Objects.Properties (truthy)
open ObjectBox (World State put Brand)
open ValueChoice (eval Runs eval_iff)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken booleanToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)

def counter (first : Bool) := if first then "cond1Count" else "cond2Count"
def callee (first : Bool) := if first then "cond1" else "cond2"

/-- Both closures are nullary, and retain the same outer variable cells. -/
def closure (h : World) (name : String) : World :=
  let proto : Object := {prototype := some Brand.ordinary.prototype,properties :=
    [GeneratorMeta.hidden "constructor" (.object (h.nodes.length+1)) true]}
  let (p,t) := h.allocate proto
  let (i,u) := t.allocate (GeneratorMeta.fn Brand.function.prototype name 0
    [GeneratorMeta.link p true])
  put u name (.object i)

def base := put (put ObjectBox.initial (counter true) (num 0)) (counter false) (num 0)
def initial := closure (closure base (callee true)) (callee false)
def functionId (first : Bool) := base.nodes.length + if first then 1 else 3

def increment (first : Bool) : Compound.Command :=
  .evaluate (.update (counter first) (.binary .add) (.literal (num 1)))

def updated (first : Bool) := put initial (counter first) (num 1)

theorem assigned (first : Bool) :
    Compound.Step initial (increment first) (updated first) := by
  apply Compound.step_iff.mp
  cases first <;> kernel_rfl

theorem installed (first : Bool) :
    ObjectBox.lookup initial (callee first) = some (.object (functionId first)) ∧
    initial.node (functionId first) = some (GeneratorMeta.fn Brand.function.prototype
      (callee first) 0 [GeneratorMeta.link (functionId first - 1) true]) := by
  cases first <;> exact ⟨rfl,rfl⟩

def invoke (h : World) (first : Bool) : Option (V × World) := do
  guard (ObjectBox.lookup h (callee first) = some (.object (functionId first)))
  let t ← Compound.step h (increment first)
  if first then pure (ObjectBox.literalObject t []) else pure (.undef,t)

inductive Atom where
  | literal (b : Bool)
  | hasKey
  | fallback

def read : ValueChoice.Action State Atom
  | .literal b,h => some (.normal (flag b),h)
  | .hasKey,h => do
    let (.object i,t) ← invoke h true | none
    let d ← Objects.search t i (.string []) t.nodes.length
    pure (.normal (flag d.isSome),t)
  | .fallback,h => do
    let (v,t) ← invoke h false
    pure (.normal v,t)

def initializer (b : Bool) : Tree Atom :=
  .cond (.leaf (.literal b)) (.leaf .hasKey) (.leaf .fallback)

def objectResult := ObjectBox.literalObject (updated true) []
def finalHeap (b : Bool) := if b then objectResult.2 else updated false
def answer (b : Bool) := if b then flag false else Objects.Value.undef

theorem lookup_empty :
    Objects.Search objectResult.2 (updated true).nodes.length (.string [])
      objectResult.2.nodes.length none := by
  apply Objects.search_iff.mpr
  kernel_rfl

theorem called (b : Bool) :
    invoke initial b = some (if b then objectResult else (.undef,updated false)) := by
  cases b <;> kernel_rfl

theorem selected (b : Bool) :
    Runs read (initializer b) initial (.normal (answer b),finalHeap b) := by
  rw [← eval_iff]
  have head : eval read (.leaf (.literal b)) initial = some (.normal (flag b),initial) := rfl
  rw [initializer,ValueChoice.test head]
  cases b with
  | false =>
    change read .fallback initial = _
    rw [read,called]
    rfl
  | true =>
    change read .hasKey initial = _
    rw [read,called]
    rfl

theorem counts (b : Bool) :
    ObjectBox.lookup (finalHeap b) (counter b) = some (num 1) ∧
    ObjectBox.lookup (finalHeap b) (counter (!b)) = some (num 0) ∧
    (finalHeap b).nodes.length = initial.nodes.length + if b then 1 else 0 := by
  cases b <;> exact ⟨rfl,rfl,rfl⟩

end JsProof.Test262.BranchSyntax
