import JModelIteratorConcatMetadata
import FlowClassOrdinaryTag

/-!
A tag lookup uses ordinary property access and carries the post-getter heap. The helper and prototype must expose both request methods. The instance check looks up the constructor prototype before traversing the helper chain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ConcatMetadata
open Test262 Objects
open GeneratorMeta (V)
open IteratorPlan (Binding staticRead)
open IteratorTrace (Memory Response data root setLocal localValue helperProto reserve)
open IteratorBox.Driver (Actions core byRequest property)
open IteratorConcat (Session concatId installed)
open Iteration.Helper (Request phase)
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch
  isolate isolate_eq update update_eq)
open IteratorConcatMeta (entry initial inspected tagOps linked)
open IteratorInner.ValuesPath (beginAt actions)
open IteratorTrace (Cell valuesFn)
open IteratorFrom (ObjectResult func)
open IteratorInner (mapActions extend)
open GeneratorMeta (ascii key Probe)
open IteratorPlan (iterCtor)
open IteratorShape (functionProto)
open ConcatClient (begin begin_eq)

def reader : Flow.OrdinaryTag.Reader Cell Empty Empty :=
  fun i k receiver => .read fun h =>
    Flow.OrdinaryAccess.get (TypedIntrinsic.dispatch (core actions).call)
      i k receiver h.nodes.length

theorem read_iff : Flow.OrdinaryTag.Reads Flow.Linear.machine tagOps reader := by
  intro i k receiver h r t
  rw [reader,Flow.Runs.read_iff]
  exact Flow.OrdinaryAccess.get_iff (TypedIntrinsic.dispatches (core actions).call)
    i k receiver h.nodes.length

def inspect (p : ObjectId) (s : Session) (tag : Values.Datum) : Code Memory Unit :=
  .read fun h => fetch (IteratorProps.parentOf h s.id) fun base =>
    insist (decide (base = p)) <|
    insist (linked h s.id p .next && linked h s.id p .leave) <|
    (Flow.OrdinaryTag.compile tagOps reader (.object s.id)).bind fun
    | .normal v => .read fun t => insist (!(data t).invalid) <|
      insist (decide (v = .primitive tag)) (.done ())
    | _ => .blocked "tag lookup did not return normally"

theorem inspect_eq (p : ObjectId) (s : Session) (tag : Values.Datum) (h : Memory) :
    store (inspect p s tag) h = IteratorConcatMeta.inspect h p s tag := by
  rw [inspect,store_read,store_fetch,IteratorConcatMeta.inspect]
  apply continue_eq
  intro base
  rw [store_test,store_test,store_bind,
      Flow.Linear.effect_of_implements (Flow.OrdinaryTag.compiled read_iff _)]
  apply continue_eq
  rintro ⟨⟩
  apply continue_eq
  rintro ⟨⟩
  apply continue_eq
  rintro ⟨status,t⟩
  cases status with
  | normal v =>
    dsimp only
    rw [store_read,store_test,store_test]
    rfl
  | _ => rfl

def instanceCheck (a : Actions) (args : List V) : Code Memory Unit :=
  (begin a args).bind fun s => .read fun t =>
    fetch (IteratorShape.readPrototype t iterCtor) fun p =>
      fetch (Lineage.contains t s.id p) fun yes => insist yes (.done ())

theorem instance_eq (a : Actions) (args : List V) (h : Memory) :
    store (instanceCheck a args) h = IteratorConcatMeta.instanceCheck a h args := by
  rw [instanceCheck,store_bind,begin_eq,IteratorConcatMeta.instanceCheck]
  apply continue_eq
  rintro ⟨s,t⟩
  dsimp only
  rw [store_read,store_fetch,IteratorShape.hasInstance]
  cases IteratorShape.readPrototype t iterCtor with
  | none => rfl
  | some p =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [store_fetch]
    cases Lineage.contains t s.id p with
    | none => rfl
    | some yes => cases yes <;> rfl

def instances (r : ObjectResult) : Code Memory Unit :=
  (instanceCheck actions []).bind fun _ => .read fun h =>
    let spec : IteratorConcat.SourceObject :=
      ⟨⟨none,none,none,.result r.done (some r.value)⟩,.absent⟩
    let (target,t) := IteratorConcat.make {heap := h} spec
    let (i,u) := IteratorConcat.wrap t (.known target)
    .write u.heap (instanceCheck (IteratorConcat.actions u) [.object i])

theorem instances_eq (r : ObjectResult) :
    store (instances r) initial = IteratorConcatMeta.instances r := by
  rw [instances,store_then,instance_eq,IteratorConcatMeta.instances]
  apply continue_eq
  intro h
  rw [store_read,store_write,instance_eq]

end JsProof.JSCert.Registered.ConcatMetadata
