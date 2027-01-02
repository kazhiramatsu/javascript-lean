import FlowKeyedGroupFill
import FlowKeyedCombineSpread
import FlowKeyedTableCommands

/-!
Object.keys consults own enumerable string keys. Map.keys checks
both method identities and walks the entire live table. Arguments
to get and size follow the selected Map method and receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedGroupComposition
open Values Objects Flow.Linear KeyedGroup
open GeneratorMeta (V key num flag guarded unpack repack)
open Keyed.Groups (Mode Rows Request)
open KeyedGate (Trace)
open KeyedSet (Enough)
open ObjectBox (World)
variable {x : Exercise} {h t : Memory} {out : Finished x} {m : Mode} {gs : Rows}
  {r : Registers} {v k : V} {vs : List V} {o : Output} {u : Option Output} {c : Check}
  {cs : List Check} {fuel : Nat} {xs ys : List Exercise}
  {p : KeyedGroup.Program} {use : Use} {strict : Bool}


open KeyedTableComposition (expect expect_eq)
open KeyedCombineComposition (entries all_entries)

def keys (o : Output) : Mode → Query.Op (List V)
  | .property => fetch (o.env.heap.node o.id) fun n => .done (n.ownKeys.filterMap (enumerable n))
  | .collection =>
    (expect o.env.heap o.id (key "keys") (.object (KeyedIterator.method .map .keys))).bind fun _ =>
    fetch (o.env.table o.id) fun
      | ⟨.map,xs⟩ =>
        (expect o.env.heap (KeyedIterator.iterProto .map) (key "next")
          (.object (KeyedIterator.nextId .map))).bind fun _ =>
        (isolate (.openAt 0) (entries xs (Keyed.size xs+1))).bind fun result =>
          .done (result.1.map Keyed.Entry.key)
      | _ => .blocked "missing map entries"

theorem keys_eq (o : Output) (m : Mode) :
    Query.eval (keys o m) = KeyedGroup.keys o m := by
  cases m with
  | property => rw [keys,Query.lookup,KeyedGroup.keys];rfl
  | collection =>
    rw [keys,Query.bind,expect_eq,KeyedGroup.keys]
    apply continue_eq;intro _
    rw [Query.lookup]
    apply continue_eq;rintro ⟨kind,xs⟩
    cases kind with
    | map =>
      dsimp only
      rw [Query.bind,expect_eq]
      apply continue_eq;intro _
      rw [Query.bind,Query.run,trace_iff.mp (all_entries xs)];rfl
    | _ => rfl

theorem keys_iff : Query.eval (keys o m) = some vs ↔ KeysRead o vs m := by
  rw [keys_eq]
  refine ⟨keys_sound,?_⟩
  intro seen
  cases m with
  | property =>
    obtain ⟨_,node,rfl⟩ := seen
    exact repack node rfl
  | collection =>
    obtain ⟨read,step,table,es,hit,visits,rfl⟩ := seen
    have same : Keyed.elements table = es := Keyed.visits_iff.mp visits
    rw [← same]
    exact repack (KeyedTable.verify_iff.mpr read)
      (repack hit (repack (KeyedTable.verify_iff.mpr step) rfl))

def invokeMap (o : Output) (q : Keyed.Method) (args : List V) : Query.Op V :=
  (KeyedTableComposition.targetOf o.env o.id ⟨q,none,[]⟩).bind fun target =>
  (isolate o.env (KeyedTableComposition.invokePlan target q args)).bind fun
    | (.normal value,_) => .done value
    | _ => .blocked "abrupt Map operation"

theorem invokeMap_eq (o : Output) (q : Keyed.Method) (args : List V) :
    Query.eval (invokeMap o q args) = KeyedGroup.invokeMap o q args := by
  rw [invokeMap,Query.bind,KeyedTableComposition.target_eq,KeyedGroup.invokeMap]
  apply continue_eq;intro _
  rw [Query.bind,Query.run,KeyedTableComposition.invoke_eq]
  apply continue_eq;rintro ⟨c,t⟩;cases c <;> rfl

theorem invokeMap_iff {q : Keyed.Method} {args : List V} :
    Query.eval (invokeMap o q args) = some v ↔ Invoked o v q args := by
  rw [invokeMap_eq]
  refine ⟨invokeMap_sound,?_⟩
  rintro ⟨_,_,sel,did⟩
  exact repack (KeyedTable.select_iff.mpr sel) (repack (KeyedTable.invoke_iff.mpr did) rfl)

def members (o : Output) (k : V) : Mode → Query.Op V
  | .collection => invokeMap o .get [k]
  | .property => fetch (keyOf k) fun q => fetch (ObjectBox.read o.env.heap o.id q) .done

theorem members_eq (o : Output) (k : V) (m : Mode) :
    Query.eval (members o k m) = KeyedGroup.members o k m := by
  cases m with
  | collection => exact invokeMap_eq ..
  | property =>
    rw [members,Query.lookup,KeyedGroup.members]
    exact continue_eq fun _ => Query.read _

theorem members_iff : Query.eval (members o k m) = some v ↔ MembersRead o k v m := by
  cases m with
  | collection => exact invokeMap_iff
  | property =>
    rw [members_eq]
    refine ⟨members_sound,?_⟩
    rintro ⟨_,hit,valid⟩
    exact repack hit (ClassBoxed.data_iff.mpr valid)

end JsProof.Test262.KeyedGroupComposition
