import Test262TemplateExpressions
import Test262ArrowTemplateDivision

/-!
Ordinary global data slots. Postfix ++ converts a Number, adds exactly
one with binary64 rounding, writes the new Number and returns the old Number.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateSteps
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open AnnexProperty (allowed permit)
open TemplateExpressions
open Compound.ArithmeticNumber (sum quotient)
open ArrowBindings (Store)

/-- Objects and symbols cannot be interpolation operands here. -/
def numeric : Strings.Ops Unit :=
  ⟨StringScripts.codec,⟨fun _ _ _ => none,fun _ _ => false,fun _ _ _ _ => none⟩,
   Symbols.Constant.toPrimitive.id,fun _ _ => none⟩

def globalId := ArrowBindings.initial.nodes.length

def beginScript (names : List String) :=
  (ArrowBindings.initial.allocate (VariableHoist.allocate false (names.map key))).2

def read (h : Store) (name : String) : Option V := do
  let g ← h.node globalId
  VariableGlobal.value g (.name name)

def write (h : Store) (name : String) (value : V) : Option Store := do
  let g ← h.node globalId
  let next ← VariableGlobal.write g (.name name) value
  pure (h.setNode globalId next)

theorem readback (hit : write h k v = some t) :
    read t k = some v ∧ ∀ x, key x ≠ key k → read t x = read h x := by
  obtain ⟨g,node,hit⟩ := unpack hit
  obtain ⟨o,put,hit⟩ := unpack hit
  cases hit
  change LexicalDynamic.put g (key k) v = some o at put
  unfold LexicalDynamic.put at put
  cases own : g.own (key k) with
  | some d =>
    rw [own] at put
    cases d with
    | accessor => cases put
    | data old writable en cfg =>
      cases writable with
      | false => cases put
      | true =>
        cases put
        constructor
        · rw [read,Heap.node_setNode node]
          change VariableGlobal.value _ (.name k) = _
          rw [VariableGlobal.value,VariableGlobal.Reference.target,Object.own_put]
        · intro x ne
          simp only [read,Heap.node_setNode node,node,Bind.bind,Option.bind,
            VariableGlobal.value,VariableGlobal.Reference.target,Object.own_put_other g ne]
  | none =>
    rw [own] at put
    cases ext : g.extensible with
    | true =>
      rw [ext] at put
      cases put
      constructor
      · rw [read,Heap.node_setNode node]
        change VariableGlobal.value _ (.name k) = _
        rw [VariableGlobal.value,VariableGlobal.Reference.target,Object.own_put]; rfl
      · intro x ne
        simp only [read,Heap.node_setNode node,node,Bind.bind,Option.bind,
          VariableGlobal.value,VariableGlobal.Reference.target,Object.own_put_other g ne]
    | false => rw [ext] at put; cases put

def post (name : String) (h : Store) : Option (Outcome Unit V) := do
  let .primitive (.number old) ← read h name | none
  let next ← sum old (.ofNat 1)
  pure (.normal (.primitive (.number old)),← write h name (.primitive (.number next)))

inductive Incremented (name : String) (h : Store) : Outcome Unit V → Prop where
  | number : read h name = some (.primitive (.number old)) →
      sum old (.ofNat 1) = some next → write h name (.primitive (.number next)) = some t →
      Incremented name h (.normal (.primitive (.number old)),t)

theorem post_iff (name h out) : post name h = some out ↔ Incremented name h out := by
  constructor
  · intro ok
    obtain ⟨v,fetch,ok⟩ := unpack ok
    cases v with
    | primitive d =>
      cases d with
      | number _ =>
        obtain ⟨_,added,ok⟩ := unpack ok
        obtain ⟨_,put,ok⟩ := unpack ok
        cases ok
        exact .number fetch added put
      | _ => cases ok
    | _ => cases ok
  · intro ok
    cases ok with
    | number fetch added put => exact repack fetch (repack added (repack put rfl))

theorem Incremented.retains (ok : Incremented name h (.normal v,t)) :
    read h name = some v ∧
    (∃ old next, v = .primitive (.number old) ∧ sum old (.ofNat 1) = some next ∧
      read t name = some (.primitive (.number next))) ∧
    ∀ x, key x ≠ key name → read t x = read h x := by
  cases ok with
  | number fetch added put =>
    exact ⟨fetch,⟨_,_,rfl,added,(readback put).1⟩,(readback put).2⟩

end JsProof.Test262.TemplateSteps
