import FlowTypedArrayBrandReference

/-!
Typed array creation allocates a backing buffer and then a view of
the correct element width. DataView arguments use a separate internal
slot. Getter extraction retains its fresh descriptor allocation.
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


open Objects.TypedArrays (Element)

def typed (element : Element) (count : Nat) : Code Store V :=
  (buffer (.fresh (count*element.bytes))).bind fun ref =>
    match ref with
    | .object obj => allocate (.typed ⟨element,obj,0,some count⟩)
    | _ => .blocked "invalid fresh buffer"

theorem typed_eq (element : Element) (count : Nat) (h : Store) :
    effect (typed element count) h =
      some (.object (h.withBuffer element count).next,h.withArray element count) := rfl

theorem typed_valid {element : Element} {count : Nat} {obj : ObjectId}
    (ok : Trace (typed element count) h (.object obj) t) :
    TypedArrays.validate t.slots t.load (.object obj) =
      .normal ⟨obj,h.view element count,.live (count*element.bytes)⟩ := by
  rw [Trace,trace_iff,typed_eq] at ok
  cases ok
  exact array_valid _ _ _

def view (b : Buffer) (offset n : Nat) : Code Store V :=
  (buffer b).bind fun ref =>
    match ref with
    | .object obj => .read fun t =>
      match t.load obj with
      | .detached => .blocked "detached backing buffer"
      | .live size => Flow.Linear.require (offset+n ≤ size) (allocate (.dataView obj offset n))
    | _ => .blocked "invalid backing buffer"

theorem view_eq (b : Buffer) (offset n : Nat) (h : Store) :
    effect (view b offset n) h = Atom.eval h (.dataView b offset n) := by
  rw [view,Flow.Linear.sequence,DataViewFlow.buffer_eq,Atom.eval]
  apply continue_eq
  rintro ⟨v,t⟩
  cases v with
  | object obj =>
    dsimp only
    rw [effect]
    cases t.load obj with
    | detached => rfl
    | live size =>
      dsimp only
      rw [require_eq]
      apply continue_eq
      intro
      rfl
  | _ => rfl

def descriptor (base : Root) (key : Member) (readGetter : Bool) : Code Store V :=
  (root base).bind fun value =>
    match value with
    | .object obj =>
      fetch (accessor obj key) fun entry =>
        (allocate (.descriptor entry)).bind fun result =>
          .done (if readGetter then .object entry.id else result)
    | _ => .blocked "invalid descriptor receiver"

theorem descriptor_eq (base : Root) (key : Member) (readGetter : Bool) (h : Store) :
    effect (descriptor base key readGetter) h = Atom.eval h (.descriptor base key readGetter) := by
  rw [descriptor,Flow.Linear.sequence,root_eq,Atom.eval]
  cases base.value h with
  | none => rfl
  | some value =>
    cases value with
    | object obj =>
      dsimp only [Option.bind_eq_bind,Option.bind,pure]
      cases accessor obj key <;> cases readGetter <;> rfl
    | _ => rfl

end JsProof.Test262.TypedArrayBrandComposition
