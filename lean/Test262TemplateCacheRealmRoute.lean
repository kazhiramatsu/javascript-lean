import Test262TemplateCacheRealmRead

/-!
Install, update and read the caller's var bindings. Ordinary [[Get]] on other.eval selects the eval intrinsic of the newly created realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateCacheRealm
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open AnnexProperty (allowed permit)
open ArrowBindings (Store)
open TemplateValues.Template (Site State Entry Request Live request request_iff base)
open TemplateValues.Template (Parts)
open TemplateCache (advance identity Advance Coherent)
open TemplateCache.Invoke (Code Env Arg closure allocated invoke Called invoke_iff)
open TemplateCache (assign global Apart)
open ArrowBindings (property property_observed)

def declared : Object :=
  VariableHoist.allocate false (["other","strings1","strings2"].map key)

def setup (a : CallResult) : Option Object := do
  let g ← assign declared "other" (.object 9)
  let h ← assign g "strings1" (returned a)
  guard (global h "other" = some (Objects.Value.object 9))
  guard (property a.world.heap (.object 9) (key "eval") = some (Objects.Value.object 8))
  pure h

structure Routing (a : CallResult) (h : Object) : Prop where
  assigned : ∃ g, assign declared "other" (.object 9) = some g ∧
    assign g "strings1" (returned a) = some h
  globalRef : global h "other" = some (Objects.Value.object 9)
  callee : property a.world.heap (.object 9) (key "eval") = some (Objects.Value.object 8)

theorem setup_iff : setup a = some h ↔ Routing a h := by
  constructor
  · intro ok
    obtain ⟨g,set,ok⟩ := unpack ok
    obtain ⟨u,save,ok⟩ := unpack ok
    obtain ⟨_,read,ok⟩ := unpack ok
    obtain ⟨_,get,ok⟩ := unpack ok
    cases ok
    exact ⟨⟨g,set,save⟩,allowed read,allowed get⟩
  · rintro ⟨⟨g,set,save⟩,read,get⟩
    exact repack set (repack save (repack (permit read) (repack (permit get) rfl)))

theorem imported {a : CallResult} {left : Code} (call : Called first home base left nilEnv a)
    (route : Routing a h) :
    a.world.heap.node 9 = some foreignGlobal ∧
    a.world.heap.node 8 = some evalFn ∧
    Objects.Get FunctionNew.deny a.world.heap 9 (key "eval") (.object 9)
      a.world.heap.nodes.length (.normal (.object 8),a.world.heap) :=
  ⟨call.issued.preserves (by rfl),call.issued.preserves (by rfl),property_observed route.callee⟩

def test (h : Object) (a b : CallResult) : Option Object := do
  let g ← assign h "strings2" (returned b)
  guard (global g "strings1" = some (returned a))
  guard (global g "strings2" = some (returned b))
  guard (a.pointer ≠ b.pointer)
  pure g

structure Observed (h : Object) (a b : CallResult) (g : Object) : Prop where
  wrote : assign h "strings2" (returned b) = some g
  left : global g "strings1" = some (.object a.pointer)
  right : global g "strings2" = some (.object b.pointer)
  notSameValue : a.pointer ≠ b.pointer

theorem test_iff : test h a b = some g ↔ Observed h a b g := by
  constructor
  · intro ok
    obtain ⟨u,save,ok⟩ := unpack ok
    obtain ⟨_,lhs,ok⟩ := unpack ok
    obtain ⟨_,rhs,ok⟩ := unpack ok
    obtain ⟨_,cmp,ok⟩ := unpack ok
    cases ok
    exact ⟨save,allowed lhs,allowed rhs,allowed cmp⟩
  · rintro ⟨save,lhs,rhs,cmp⟩
    exact repack save (repack (permit lhs) (repack (permit rhs) (repack (permit cmp) rfl)))

end JsProof.Test262.TemplateCacheRealm
