import FlowTypedArrayBrandAllocate

/-!
Evaluate one argument in the current store. A concise method allocates
its home object first. Bindings preserve the selected receiver identity
and are installed only after initializer effects have completed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayBrandComposition
open Objects Flow.Linear TypedArrayBrands
open DataViewFlow (Trace scriptPlan allocate buffer assignName)
variable {h t u : Store} {args more : List Atom} {actuals : List V} {v base : V}
  {r : Ref} {kind : Dispatch} {probe : Probe} {event : Observation}
  {s : Statement} {out : Option Observation} {xs ys p : TypedArrayBrands.Program}
  {es : List Observation} {strict : Bool}


def atom : Atom → Code Store V
  | .scalar x => fetch x.eval fun v => .done (.primitive v)
  | .ref r => (resolveRef r).bind fun pair =>
      match pair.1 with
      | .returned value => .done value
      | .fail _ => .blocked "abrupt argument"
  | .plain => allocate .plain
  | .array => allocate .array
  | .symbol => .read fun h => .write h.symbol.2 (.done h.symbol.1)
  | .function => allocate .function
  | .concise => (allocate .plain).bind fun _ => allocate .concise
  | .arrayBuffer size => buffer (.fresh size)
  | .dataView b offset n => view b offset n
  | .int8Array count => typed .int8 count
  | .descriptor base key readGetter => descriptor base key readGetter

theorem atom_eq (a : Atom) (h : Store) :
    effect (atom a) h = a.eval h := by
  cases a with
  | scalar x =>
    rw [atom,Atom.eval]
    cases x.eval <;> rfl
  | ref r =>
    rw [atom,Flow.Linear.sequence,reference_eq,Atom.eval]
    cases r.get h with
    | none => rfl
    | some pair => obtain ⟨answer,base⟩ := pair; cases answer <;> rfl
  | dataView b offset n => exact view_eq b offset n h
  | descriptor base key readGetter => exact descriptor_eq base key readGetter h
  | _ => rfl

def declare (name : String) (expr : Atom) : Code Store Unit :=
  .read fun h => Flow.Linear.require (h.lookup name = none)
    ((atom expr).bind fun v => assignName name v)

theorem declare_eq (name : String) (expr : Atom) (h : Store) :
    Flow.Linear.store (declare name expr) h = do
      guard (h.lookup name = none)
      let (v,t) ← expr.eval h
      return t.declare name v := by
  rw [declare,store_read,store_require]
  apply continue_eq
  intro
  rw [store_bind,atom_eq]
  apply continue_eq
  rintro ⟨v,t⟩
  rfl

end JsProof.Test262.TypedArrayBrandComposition
