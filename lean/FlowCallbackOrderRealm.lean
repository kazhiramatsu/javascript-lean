import FlowCallbackOrderSchedule

/-!
A literal allocates an actual array and records its identity. Read its
inherited sort method before allocating the comparator closure. Failed
lookups cannot advance to the allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.CallbackOrderComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object ObjectId)
open Objects
open GeneratorMeta (V key num)
open Values (Number Text)
open SortScripts (Realm)
open CallbackOrder (Setup Sign Schedule Admitted Correct Wrote elements slots descending
  base callback method dispatch)
variable {A B : Type} {strict : Bool} {h t u : Realm} {s : Setup}
  {xs ys : List Nat} {p : CallbackOrder.Program}
open Flow.Linear.Gate (receiving)
open SearchEffects.HookFlow (load load_effect)

def literal (ns : List Nat) : Code Realm ObjectId :=
  fetch (Arrays.literal (some ArrayScripts.arrayProto) (slots ns)) fun o =>
    .read fun h =>
    match ArrayScripts.allocate (SearchEffects.project h) o with
    | (.object i,t) => .write (SearchEffects.merge h t) (.done i)
    | _ => .blocked "array allocation failed"

theorem literal_eq (ns h) : effect (literal ns) h = CallbackOrder.literal h ns := by
  rw [literal,Flow.Linear.lookup,CallbackOrder.literal]
  cases Arrays.literal (some ArrayScripts.arrayProto) (slots ns) <;> rfl

theorem fresh {i ns} (ok : Trace (literal ns) h i t) :
    ∃ obj, h.node i = none ∧ t.node i = some obj ∧
      obj.prototype = some ArrayScripts.arrayProto ∧
      Arrays.lengthOf obj = some (ns.length,true) ∧
      ∀ k, k < Arrays.maxLength →
        obj.own (Assign.indexKey k) = (Arrays.slot (slots ns) k).map Descriptor.fresh := by
  rw [Trace,trace_iff,literal_eq] at ok
  exact CallbackOrder.literal_heap ok

def setup (ns : List Nat) : Code Realm Setup :=
  (literal ns).bind fun i =>
  (load i (SortScripts.key .sort)).bind fun
    | .normal (.object actual) => require (actual = method) <|
      .read fun t =>
        let (j,u) := t.allocate callback
        .write u (.done ⟨i,j,u⟩)
    | _ => .blocked "array sort method missing"

theorem setup_eq (ns) :
    effect (setup ns) base = (CallbackOrder.setup ns).map (fun s => (s,s.heap)) := by
  rw [setup,sequence,literal_eq,CallbackOrder.setup]
  cases CallbackOrder.literal base ns with
  | none => rfl
  | some pair =>
    obtain ⟨i,h⟩ := pair
    dsimp only [Bind.bind,Option.bind]
    rw [sequence,load_effect]
    cases SearchEffects.getProperty h i (SortScripts.key .sort) with
    | none => rfl
    | some pair =>
      obtain ⟨result,t⟩ := pair
      rcases result with (_|actual|_)|_|_ <;> try rfl
      dsimp only [Bind.bind,Option.bind]
      rw [require_eq]
      cases (guard (actual = method) : Option Unit) <;> rfl

theorem setup_iff : Trace (setup xs) base s h ↔
    CallbackOrder.setup xs = some s ∧ h = s.heap := by
  rw [Trace,trace_iff,setup_eq]
  constructor
  · cases CallbackOrder.setup xs with
    | none => intro no;cases no
    | some => intro yes;cases yes;exact ⟨rfl,rfl⟩
  · rintro ⟨yes,rfl⟩;rw [yes];rfl

end JsProof.Test262.CallbackOrderComposition
