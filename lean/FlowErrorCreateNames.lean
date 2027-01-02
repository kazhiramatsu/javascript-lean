import FlowErrorCreateKeys

/-!
Compile a dense forEach over Object.getOwnPropertyNames. The callback
sees the snapshot taken before the first call, even if it mutates the
source object. The array length bound follows from successful allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorCreateCopyComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key)
open Values (Text Datum)
open Objects.Enumerate (Created onlyNames)
variable {S : Type} {h t : Heap S} {i j : ObjectId} {k : Key} {s : Text}
  {f : Objects.Arrays.Factory S}
  {left right : List Objects.Value} {keys : List Key} {names : List Datum}

open Objects.DenseForEach (Body Traversed)
open Objects.OwnNames (Passed)

abbrev Step (S : Type) := Nat → Datum → Code (Heap S) Unit

def Implements (act : Step S) (body : Body (Heap S)) :=
  ∀ n x w, store (act n x) w = body n x w

variable {act : Step S} {body : Body (Heap S)} {n : Nat} {obj : Objects.Object}

def walk (act : Step S) : Nat → List Datum → Code (Heap S) Unit
  | _,[] => .done ()
  | n,x :: xs => (act n x).bind fun _ => walk act (n+1) xs

theorem walk_iff (models : Implements act body) :
    Trace (walk act n names) h () t ↔ Traversed body n names h t := by
  induction names generalizing h n with
  | nil =>
    exact ⟨fun path => by cases (done_iff.mp path).2; exact .nil,
      fun path => by cases path; exact done_iff.mpr ⟨rfl,rfl⟩⟩
  | cons x xs ih =>
    rw [walk,then_iff]
    constructor
    · rintro ⟨mid,first,next⟩
      rw [Trace,store_trace,models n x h] at first
      exact .cons first (ih.mp next)
    · intro visited
      cases visited with
      | cons step rest =>
        exact ⟨_,store_trace.mpr ((models ..).trans step),ih.mpr rest⟩

def visit (factory : Objects.Arrays.Factory S) (act : Step S) (id : Nat) :
    Code (Heap S) Unit :=
  .read fun w => fetch (w.node id) fun o =>
    (Flow.Enumeration.create factory (o.ownKeys.filterMap onlyNames)).bind fun _ =>
    walk act 0 (values o.ownKeys)

theorem visit_iff (node : h.node i = some obj) (models : Implements act body) :
    Trace (visit f act i) h () t ↔ Passed f body h i t := by
  rw [Trace,trace_iff,visit,effect,node,fetch]
  rw [← trace_iff]
  refine bind_iff.trans ?_
  constructor
  · rintro ⟨id,u,created,rest⟩
    rw [Trace,trace_iff,Flow.Enumeration.create_effect] at created
    have size : (values obj.ownKeys).length ≤ Objects.ArraySearch.limit := by
      obtain ⟨_,_,built⟩ := (Objects.Enumerate.created created).shape
      rw [Objects.Arrays.literal,strings,List.length_map,List.length_map] at built
      by_cases small : (values obj.ownKeys).length ≤ Objects.Arrays.maxLength
      · exact Nat.le_trans small (by decide : Objects.Arrays.maxLength ≤ Objects.ArraySearch.limit)
      · rw [ite_eq_right small] at built; cases built
    have steps := (walk_iff models).mp rest
    refine ⟨_,id,u,?_,?_,steps,steps.executed size⟩
    · rw [← strings]; exact Objects.Enumerate.created created
    · intro call box
      refine ⟨⟨.normal id,u,[.effect (.keys i (.normal obj.ownKeys)),
        .array (obj.ownKeys.filterMap onlyNames) id]⟩,Objects.Enumerate.run_iff.mp ?_,rfl,rfl⟩
      rw [Objects.Enumerate.names node,Objects.Enumerate.observed,created]; rfl
  · rintro ⟨xs,id,u,made,observed,steps,_⟩
    cases recovered node made observed
    refine ⟨id,u,?_,(walk_iff models).mpr steps⟩
    rw [Trace,trace_iff,Flow.Enumeration.create_effect]
    exact allocated node observed

end JsProof.Test262.ErrorCreateCopyComposition
