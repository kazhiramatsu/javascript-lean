import FlowTypedWithEditWrite
import FlowTypedRangeLookup
import FlowTypedTransferDirect

/-! The function, its single write and its returned value use one
post-state. Each admissible encoding supplies the bytes for the copy. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWithEditComposition
open TypedWithEdit
open Objects.TypedArrays (Element Witness)
open TypedArrayFamily (Factory Features)
open Flow.Linear (Code effect require)
open GeneratorMeta (V)
open DataViewFlow (Trace)
variable {p : TypedWithEdit.Program} {e : Element} {f : Factory} {le : Bool}
  {k : Nat} {prior log : Objects.DataViews.History}
open TypedSetStoreComposition (assertResult assert_iff)
open TypedArrayFactoryComposition (build build_iff actual)
open TypedRangeComposition (Linked linked_iff)
open TypedTransferPlans (Direct direct_iff)
open TypedAnswerComposition (each_iff)
open TypedArraySetup (factories)

def setup (p : TypedWithEdit.Program) (f : Factory) (e : Element) : Code Unit Unit :=
  let q := TypedArraySetup.Request.via p.initial.length
  assertResult (build q e f) (actual q e f)

def Seen (p : TypedWithEdit.Program) (k : Nat) (f : Factory) (e : Element) :=
  (∀ cap, Linked "with" TypedWith.method (TypedStaticStore.layout p.initial.length e f) cap) ∧
    ∀ le, ∃ prior log, Run p k e f le prior log

theorem seen_iff :
    (Trace (setup p f e) () () () ∧ Seen p k f e) ↔ Visited p k e f := by
  rw [setup]
  dsimp only
  rw [assert_iff,build_iff,and_iff_left rfl]
  constructor
  · rintro ⟨built,lookup,runs⟩
    exact ⟨built,fun cap => linked_iff.mp (lookup cap),
      fun le => (exists_congr fun _ => exists_congr fun _ => run_iff).mp (runs le)⟩
  · intro old
    exact ⟨old.built,fun cap => linked_iff.mpr (old.method cap),
      fun le => (exists_congr fun _ => exists_congr fun _ => run_iff).mpr (old.complete le)⟩

def Checked (p : TypedWithEdit.Program) :=
  p.family ≠ .all ∧
  Trace (update p) TypedWithEdit.start (.normal ()) p.post ∧
  Trace (hook p (.object 2) (.object 1) []) TypedWithEdit.start
    (.normal (.primitive p.replacement)) p.post ∧
  p.post.extra.edits = [p.edit] ∧
  ∃ k, Selection p k ∧ ∀ flags : Features, ∀ half, Direct (setup p) (Seen p k)
    (p.family.elements half) (factories .mutable flags)

theorem checked_iff : Checked p ↔ Passed p := by
  rw [Checked,Trace,Flow.Linear.trace_iff,update_effect,Trace,Flow.Linear.trace_iff,hook_effect]
  constructor
  · rintro ⟨single,written,call,once,k,selected,all⟩
    refine ⟨single,written,call,once,k,selection_iff.mp selected,?_⟩
    intro flags half
    rw [each_iff]
    exact (direct_iff (fun _ _ => seen_iff)).mp (all flags half)
  · rintro ⟨single,written,call,once,k,selected,all⟩
    refine ⟨single,written,call,once,k,selection_iff.mpr selected,?_⟩
    intro flags half
    exact (direct_iff (ok:=fun f e => Visited p k e f)
      (fun _ _ => seen_iff)).mpr (each_iff.mp (all flags half))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedWithEdit.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedWithEdit.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedWithEditComposition
