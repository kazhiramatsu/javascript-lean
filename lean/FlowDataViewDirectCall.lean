import FlowDataViewDirectInput

/-!
Direct construction specializes the general creation plan. Argument
resolution performs no conversion callbacks. Conversion may allocate
an exception or record a method call, even on a rejected request.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewDirectComposition
open Objects Objects.DataViews Flow.Linear DataViewDirect
open DataViewRange (State)
open DataViewBytes (World Offset)
open DataViewFlow (Trace)
open DataViewBytesComposition (inside inside_eq)
open TypedArrayBrands (V)
variable {h t u : World} {r : Request} {args : Operands} {item : Statement} {event : Event}
  {xs ys p : DataViewDirect.Program} {log : List Event} {strict : Bool}


open Construction
open DataViewBytesComposition (index)

theorem converted (o : Offset) :
    DataViewFlow.Converts (index o) (DataViewDirect.convert o) := by
  intro s
  obtain ⟨plan,called⟩ := o
  cases called with
  | none => exact DataViewFlow.coerces plan s
  | some m =>
    obtain ⟨id,key,ret⟩ := m
    cases key with
    | valueOf => exact DataViewFlow.coerces plan (Offset.invoke s (some ⟨id,.valueOf,ret⟩))
    | toString => exact DataViewFlow.coerces plan (Offset.invoke s (some ⟨id,.toString,ret⟩))

def reserve : DataViewFlow.Coerce State Created :=
  .read fun s => .done (.ok ⟨s.heap.next,prototype⟩)

theorem reserved : DataViewFlow.Converts reserve fresh := fun _ => rfl

theorem counted (args : Operands) (construct : Bool) :
    DataViewCreation.Counts (args.count.map index) (args.input construct).count := by
  dsimp only [Operands.input]
  cases args.count with
  | none => exact .absent
  | some o => exact .supplied (converted o)

def perform (r : Request) : Code World (Except Fault Construction.View) :=
  (arguments r).bind fun a =>
    inside (DataViewCreation.initializeView (a.input r.construct)
      (index a.offset) (a.count.map index) reserve)

theorem perform_eq (r : Request) (h : World) :
    effect (perform r) h = do
      let a ← r.resolve h
      let result := a.execute r.construct
      return (result.1,{h with scope := result.2}) := by
  rw [perform,Flow.Linear.sequence,arguments_eq]
  cases r.resolve h with
  | none => rfl
  | some a =>
    rw [Option.map_some]
    dsimp only [Bind.bind,Option.bind]
    rw [inside_eq,DataViewCreation.initialize_eq (input := a.input r.construct)
      (converted a.offset) (counted a r.construct) reserved]
    rfl

theorem performed {out : Except Fault Construction.View} :
    Trace (perform r) h out t ↔ ∃ a, r.resolve h = some a ∧
      Constructs (a.input r.construct) fresh a.scope (out,t.scope) ∧
      t.methods = h.methods ∧ t.writes = h.writes := by
  rw [Trace,trace_iff,perform_eq]
  cases r.resolve h with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨_,bad,_⟩; cases bad
  | some a =>
    dsimp only [Bind.bind,Option.bind,pure,Pure.pure]
    constructor
    · intro eq
      cases eq
      exact ⟨a,rfl,constructs_iff.mp rfl,rfl,rfl⟩
    · rintro ⟨b,eq,ok,methods,writes⟩
      cases eq
      have done : a.execute r.construct = (out,t.scope) := constructs_iff.mpr ok
      rw [done,← methods,← writes]

end JsProof.Test262.DataViewDirectComposition
