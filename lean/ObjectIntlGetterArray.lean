import ObjectIntlGetterLoop

/-!
GetIteratorFromMethod for the default values method and the array
iterator's next method. A dense literal contributes no own symbol.
The identity of the well-known iterator symbol is a parameter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options.Loop
open Values (Text)
open Iteration ArrayCallback

private theorem no_symbol (i : SymbolId) (n : Nat) (xs : List (Option Value)) :
    Key.symbol i ∉ (Arrays.cells n xs).map Prod.fst := by
  induction xs generalizing n with
  | nil => intro bad; cases bad
  | cons x xs ih =>
    cases x with
    | none => exact ih (n+1)
    | some v =>
      intro bad
      cases bad with
      | tail _ more => exact ih (n+1) more

theorem own (i : SymbolId) (xs : List Value) : (array xs).own (.symbol i) = none := by
  cases eq : (array xs).own (.symbol i) with
  | none => rfl
  | some d =>
    have seen := ((array xs).mem_creationOrder (.symbol i)).mpr (by rw [eq];rfl)
    cases seen with
    | tail _ more => exact False.elim (no_symbol i 0 _ more)

structure Iterated (symbol : SymbolId) (s : Service) (ns : List Text) : Prop where
  literal : Arrays.literal (some 7) ((ns.map cell).map some) = some (array (ns.map cell))
  getIterator : ∀ call, Get call (initial symbol (ns.map cell)) 8 (.symbol symbol) (.object 8)
    2 (.normal (.object 9),initial symbol (ns.map cell))
  next : ∀ call, Get call (initial symbol (ns.map cell)) 12 (field "next") (.object 12)
    2 (.normal (.object 11),initial symbol (ns.map cell))
  steps : ∃ z, Walk s (Indexed.start (initial symbol (ns.map cell)) 8 .value) ns z ∧
    z.heap.node 8 = some (array (ns.map cell)) ∧ z.cursor.source = none

theorem iterated (symbol : SymbolId) {s : Service} {ns : List Text}
    (small : ns.length ≤ Arrays.maxLength) (ok : ns.all (test s) = true) :
    Iterated symbol s ns := by
  have size : (ns.map cell).length ≤ Arrays.maxLength := by rw [List.length_map]; exact small
  refine ⟨?_,?_,?_,consume (h:=initial symbol (ns.map cell)) rfl
    (frame _ _) size (Dense.start _) ok⟩
  · rw [Arrays.literal,List.length_map,ite_eq_left size]; rfl
  · intro call
    exact ⟨some ⟨7,.data (.object 9) true false true⟩,
      .parent (o:=array (ns.map cell)) rfl (own _ _) rfl
        (.own (o:={prototype:=some 0,properties:=[(.symbol symbol,.data (.object 9) true false true)]})
          rfl (Object.own_put ({prototype:=some 0} : Object) _ _)),
      .data⟩
  · intro call
    exact ⟨some ⟨10,.data (.object 11) true false true⟩,
      .parent (o:={prototype:=some 10}) rfl rfl rfl
        (.own (o:={prototype:=some 0,properties:=[(field "next",.data (.object 11) true false true)]}) rfl rfl),
      .data⟩

end JsProof.Objects.Intl.Options.Loop
