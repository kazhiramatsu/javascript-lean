import FlowTypedArrayConstructorProbe
import FlowTypedArrayBrandDispatch

/-! The script proof starts at the empty store
and is also valid at any sibling argument cursor. It retains both the
preparation trace and the actual TypeError with its final cursor. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayConstructorComposition
open TypedArrayConstructors
open TypedArrayBrands (Entry Store)
open ConstructorCheck (Code system Trace trace_iff expect expect_iff)
open Flow (Runs)
variable {p : TypedArrayConstructors.Program} {e : Entry} {n m : Nat}
  {member : TypedArrayConstructors.Member} {seed : Option Seed}
open Flow.Linear (machine require require_iff isolate)
open TypedArrayBrandComposition (typed typed_eq)
open Objects (Calls Heap)
variable {call : Calls Unit} {h t : Store}
open ConstructorCheck (gate gate_iff)
variable {out : ConstructorCheck.Result}

def Checked (p : TypedArrayConstructors.Program) (e : Entry) :=
  ∀ (call : Calls Unit) n, ∃ m,
    Flow.VM.Trace expand (Flow.VM.start (launch call p) ({},n))
      (Flow.VM.start (.done ((e,p.initial),.typeError)) (p.initial,m))

def inert : Calls Unit := fun _ _ _ s => (.typeError,s)

theorem checked_iff : Checked p e ↔ Verified p e := by
  constructor
  · intro runs
    obtain ⟨_,one⟩ := runs inert p.initial.next
    obtain ⟨checked,construction,_,_⟩ := launch_iff.mp (Flow.VM.execution_iff.mp one)
    have found : p.constructed.find p.binding = some e := by
      cases construction with
      | reject hit _ _ _ _ => exact hit
    obtain ⟨_,callable,slot⟩ := stored_method found p.initial
    refine ⟨checked.found,found,(found_entry found).2.2,callable,slot,
      checked.observed,checked.asserted,?_⟩
    intro n
    obtain ⟨_,whole⟩ := runs inert n
    exact ⟨_,(launch_iff.mp (Flow.VM.execution_iff.mp whole)).2.1⟩
  · intro verified call n
    obtain ⟨_,construction⟩ := verified.construction n
    exact ⟨_,Flow.VM.execution_iff.mpr (launch_iff.mpr
      ⟨⟨verified.first,verified.observed,verified.asserted⟩,construction,rfl,rfl⟩)⟩

theorem rejected (checked : Checked p e) (base : TypedArrayBrands.V)
    (args : List TypedArrayBrands.V) :
    DataViewFlow.Trace (TypedArrayBrandComposition.send .construct (.object e.id) base args)
      p.initial (.fail .constructor) p.initial :=
  TypedArrayBrandComposition.send_iff.mpr ⟨(checked_iff.mp checked).construct args base,rfl⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p e stop, Arrow.Lexed strict effective ts ∧ parse ts = some p ∧ Checked p e ∧
    (∀ call, New call p e p.initial.next .typeError stop) ∧
    stop = (evaluate p.initial.next p.args).2 ∧ p.initial.next ≤ stop

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedArrayConstructors.Pass strict effective := by
  constructor
  · rintro ⟨ts,pr,entry,stop,tokens,read,checked,ran,finish⟩
    exact ⟨ts,pr,entry,stop,tokens,read,checked_iff.mp checked,new_iff.mp (ran inert),finish⟩
  · rintro ⟨ts,pr,entry,stop,tokens,read,checked,ran,finish⟩
    exact ⟨ts,pr,entry,stop,tokens,read,checked_iff.mpr checked,fun _ => new_iff.mpr ran,finish⟩

theorem pass {src header body : String} {ts : Arrow.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : Arrow.lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TypedArrayConstructors.pass bind comment tokens parsed ok strict)

end JsProof.Test262.TypedArrayConstructorComposition
