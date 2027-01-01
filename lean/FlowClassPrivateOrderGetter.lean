import FlowClassPrivateOrderRest
import FlowClassPrivateBaseThrow

/-! Allocate the getter before the object. Assignment resolution can
    preempt its call entirely. If invoked, a throw preempts the write. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateOrder.OrderFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V key num)
open Classes (Address)
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain lift atomic)

variable {h t : World} {a : Address} {s : Subject}
open ClassPrivateFields.FieldFlow (allocate)
open ClassPrivateBase.BaseFlow (harnessThrow throw_iff)

def source : ProgramStep (ObjectId × ObjectId) :=
  (allocate {}).bind fun fn =>
  (allocate (prop fn)).bind fun id => .done (id,fn)

theorem source_iff {α : Type} {k : ObjectId × ObjectId → ProgramStep α} {out} :
    Runs machine (source.bind k) h out t ↔
      let src := accessor h
      Runs machine (k (src.holder,src.getter)) src.heap out t := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨_,_,allocated,last⟩
    dsimp only [source,ClassPrivateFields.FieldFlow.allocate] at allocated
    rw [allocate_step,allocate_step] at allocated
    cases allocated
    exact last
  · intro ran
    refine ⟨_,_,?_,ran⟩
    dsimp only [source,ClassPrivateFields.FieldFlow.allocate]
    rw [allocate_step,allocate_step]
    exact .done ..

def select (pair : ObjectId × ObjectId) : ProgramStep Unit :=
  witness fun h => search h pair.1 (key "a") h.nodes.length =
    some (some ⟨pair.1,.accessor (some pair.2) none true true⟩)

theorem selected (h : World) :
    let src := accessor h
    Runs machine (select (src.holder,src.getter)) src.heap () src.heap := by
  refine (witness_iff _).mpr ⟨search_iff.mp ?_,rfl⟩
  let t := (h.allocate {}).2
  let obj := prop h.nodes.length
  have size : (accessor h).heap.nodes.length = t.nodes.length + 1 := by
    change (t.nodes ++ [obj]).length = _
    rw [List.length_append]
    rfl
  dsimp only
  rw [size]
  exact .own (t.node_allocate obj) rfl

def poison (pair : ObjectId × ObjectId) : Operation V :=
  (select pair).bind fun _ => transform (harnessThrow []) (Outcome.map Value.primitive)

def viaGetter (target : Option Address) : Operation V :=
  source.bind fun pair => assign target (match target with
    | none => (select pair).bind fun _ => .done (.throwValue .undef)
    | some _ => poison pair)

theorem early_iff {out} :
    Runs machine (viaGetter none) h out t ↔ Extracted .early none h (out,t) := by
  rw [viaGetter,source_iff,← extracted_iff]
  exact anchored (uninitialized _ _) (preempts_every_getter h (dispatch .early none))

theorem poison_iff {out} :
    Runs machine (viaGetter (some a)) h out t ↔ Extracted .poison (some a) h (out,t) := by
  rw [viaGetter,source_iff,← extracted_iff]
  obtain ⟨err,u,raised,result,_⟩ := getter_before_missing a h
  refine anchored ?_ result
  refine Runs.bind_iff.mpr ⟨_,_,(resolve_iff (some a)).mpr rfl,Runs.bind_iff.mpr
    ⟨.throwValue err,u,?_,.done ..⟩⟩
  exact Runs.bind_iff.mpr ⟨(),_,selected h,transform_iff.mpr
    ⟨_,_,throw_iff.mpr raised,rfl⟩⟩

end JsProof.Test262.ClassPrivateOrder.OrderFlow
