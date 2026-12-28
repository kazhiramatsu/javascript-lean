import Test262TemplateCache
import Test262EvalResultTransfer

/-!
A common heap for a caller and the fresh global returned by $262.createRealm. The two template maps share a representation keyed by realm.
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
abbrev CallResult := TemplateCache.Invoke.Result

/-- These ids denote distinct realms, with the same script position. -/
def home : Site := ⟨0,0,0⟩
def away : Site := ⟨1,0,0⟩

def intrinsics : Object := { prototype := some 5, properties := [] }
def evalFn := GeneratorMeta.fn 6 "eval" 1
def foreignGlobal : Object := {intrinsics with
  properties := [GeneratorMeta.hidden "eval" (.object 8) true]}

def created : State :=
  let h := (ArrowBindings.initial.allocate {prototype := none,properties := []}).2
  let h := (h.allocate (GeneratorMeta.fn 5 "" 0)).2
  let h := (h.allocate (Objects.Arrays.build (some 5) 0 [])).2
  let h := (h.allocate evalFn).2
  ⟨(h.allocate foreignGlobal).2,[]⟩

theorem disjoint :
    created.heap.node base = some (Objects.Arrays.build (some 0) 0 []) ∧
    created.heap.node 7 = some (Objects.Arrays.build (some 5) 0 []) ∧
    created.heap.node 8 = some evalFn ∧ created.heap.node 9 = some foreignGlobal ∧
    base ≠ 7 ∧ home ≠ away :=
  ⟨rfl,rfl,rfl,rfl,by decide,by intro h; cases h⟩

def first : State := (closure created "" 1).2

theorem ready : Coherent first := (allocated created "" 1).1.coherent (TemplateCache.empty _)

def proto (w : State) : Object :=
  { FunctionNew.ordinaryPrototype (w.heap.nodes.length+1) with prototype := some 5 }

def tagFn (w : State) : Object :=
  { FunctionNew.ordinaryFunction "" 1 w.heap.nodes.length with prototype := some 6 }

def enter (w : State) : State :=
  ⟨((w.heap.allocate (proto w)).2.allocate (tagFn w)).2,w.cache⟩

theorem untouched {w : State} (read : w.heap.node i = some obj) :
    (enter w).heap.node i = some obj :=
  Heap.allocate_preserves (Heap.allocate_preserves read (proto w)) (tagFn w)

theorem entering (w : State) :
    Advance w (enter w) ∧
    (enter w).heap.node w.heap.nodes.length = some (proto w) ∧
    (enter w).heap.node (w.heap.nodes.length+1) = some (tagFn w) := by
  have f := (w.heap.allocate (proto w)).2.node_allocate (tagFn w)
  have n : (w.heap.allocate (proto w)).2.nodes.length = w.heap.nodes.length+1 := by
    change (w.heap.nodes ++ [proto w]).length = _
    rw [List.length_append]
    rfl
  change (enter w).heap.node (w.heap.allocate (proto w)).2.nodes.length = _ at f
  rw [n] at f
  exact ⟨TemplateCache.grows (fun _ _ read => untouched read),
    Heap.allocate_preserves (w.heap.node_allocate _) _,f⟩

/-- A matching parse-node address in the other realm does not cause
a template cache hit, even when the two literal texts are identical. -/
theorem cross {a b : CallResult} {left right : Code} {u v : Env}
    (localCall : Called first home base left u a)
    (remoteCall : Called (enter a.world) away 7 right v b) :
    Apart a.pointer b.pointer ∧
    Live b.world.heap base a.pointer left.parts ∧ Live b.world.heap 7 b.pointer right.parts := by
  obtain ⟨_,_,apart,live⟩ :=
    identity ready localCall.issued (entering _).1 remoteCall.issued
  exact ⟨apart disjoint.2.2.2.2.2,live⟩

end JsProof.Test262.TemplateCacheRealm
