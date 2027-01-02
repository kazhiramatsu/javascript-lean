import JModelIteratorConcatBox

/-!
For every accepted input and each strictness mode the same realm is carried across the whole test list. Each guard observes the heap produced at that point, including side effects before exceptions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ConcatOpening
open Test262 Objects
open GeneratorMeta (V)
open IteratorPlan (Binding staticRead)
open IteratorTrace (Memory Response data root setLocal localValue helperProto reserve)
open IteratorBox.Driver (Actions core byRequest property)
open IteratorConcat (Session initial installed)
open Iteration.Helper (Request phase)
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch
  isolate isolate_eq update update_eq)
open IteratorConcatOpen (Primitive Argument Box)
open ConcatClient (begin ask begin_eq store_ask each each_eq)

def start : IteratorConcatOpen.Program → Memory
  | .boxed _ => IteratorConcatOpen.realm
  | _ => initial

def scriptCode : IteratorConcatOpen.Program → Code Memory Unit
  | .invalid xs => each invalid xs
  | .badResult xs => each badResult xs
  | .raised => .read fun h =>
    let (a,i,t) := IteratorConcatOpen.getter h false
    .write t (reject a [i] "Test262Error")
  | .order n x y arg => order n x y arg
  | .boxed b => boxed b

theorem code_eq (p : IteratorConcatOpen.Program) :
    store (scriptCode p) (start p) = p.run := by
  cases p with
  | invalid => exact each_eq invalid_eq _ _
  | badResult => exact each_eq bad_eq _ _
  | raised => rw [scriptCode,store_read,store_write,reject_eq]; rfl
  | order => exact order_eq _ _ _ _
  | boxed => exact boxed_eq _

def Complete (p : IteratorConcatOpen.Program) := ∃ z, Ends (scriptCode p) (start p) () z

theorem completed_iff {p : IteratorConcatOpen.Program} {z : Memory} :
    Ends (scriptCode p) (start p) () z ↔ IteratorConcatOpen.Passed p z := by
  rw [relation,store_iff,code_eq,IteratorConcatOpen.run_iff]

theorem accepted {p : IteratorConcatOpen.Program} : p.both = true ↔ Complete p := by
  rw [IteratorConcatOpen.check_iff]
  exact exists_congr fun _ => completed_iff.symm

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String} {strict : Bool} :
    IteratorConcatOpen.Pass strict src ↔
    Accepted sys w IteratorConcatOpen.lexAll IteratorConcatOpen.parse strict src Complete := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,z,lex,read,ran⟩
    exact ⟨ts,p,lex,read,z,completed_iff.mpr ran⟩
  · rintro ⟨ts,p,lex,read,z,ran⟩
    exact ⟨ts,p,z,lex,read,completed_iff.mp ran⟩

end JsProof.JSCert.Registered.ConcatOpening
