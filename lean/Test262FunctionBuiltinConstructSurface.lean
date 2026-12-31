import Test262FunctionBuiltinConstructSlot

/-! Do not read a skipped key. In particular no property access is
assumed to succeed for the restricted arguments and caller accessors. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBuiltinConstruct
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Properties (Method Table intrinsicArity standard)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open Values (Number)
open FunctionBuiltinPrototype (Tag constructors Visits visits globals functionPrototype)

structure Initial (r : Realm) (owner : Owner) (o : Object) (xs : List Text) : Prop where
  base : r.heap.node (r.owner owner) = some o
  names : o.ownKeys.filterMap Enumerate.onlyNames = xs.map (fun x => Value.primitive (.text x))
  safe : xs.length ≤ 2^53
  rows : ∀ x ∈ xs, x ∉ forbidden → Loaded r owner o x

inductive Action (r : Realm) (owner : Owner) (x : Text) : Option Text → Prop where
  | skipped : skip x = true → Action r owner x none
  | checked : skip x = false → ReadAndTested r owner x → Action r owner x (some x)

def Step (r : Realm) (owner : Owner) (x : Text) :=
  SearchName x 0 forbidden (location x) ∧ ∃ keyRead, Action r owner x keyRead

theorem no_read (protectedName : x ∈ forbidden) (ran : Action r owner x readKey) :
    readKey = none := by
  cases ran with
  | skipped => rfl
  | checked live _ => rw [(skipped x).mpr protectedName] at live; cases live

def Checked (r : Realm) (owner : Owner) (o : Object) (xs : List Text) :=
  Enumerate.fromKeys .names (r.owner owner) o.ownKeys =
    .finish (xs.map fun x => Value.primitive (.text x)) ∧ Visits xs (Step r owner)

theorem checks (ready : Initial r owner o xs) : Checked r owner o xs := by
  refine ⟨?_,visits ready.safe (fun x hit => ⟨position x,?_⟩)⟩
  · rw [Enumerate.fromKeys,ready.names]
  · cases live : skip x with
    | true => exact ⟨_,.skipped live⟩
    | false =>
      have ok : x ∉ forbidden := by
        intro bad
        rw [(skipped x).mpr bad] at live
        cases live
      exact ⟨_,.checked live (read_tested ready.base (ready.rows x hit ok))⟩

theorem named_method (ready : Initial r owner o xs)
    (visible : ascii name ∈ xs) (live : ascii name ∉ forbidden)
    (entry : Known r.node (owner.path name) m) :
    ∃ i, Get r.call r.heap (r.owner owner) (key name) (.object (r.owner owner)) 1
        (.normal (.object i),r.heap) ∧ r.callable i = true ∧ Raises r.node (owner.path name) m := by
  obtain ⟨d,v,prop,seen,classified⟩ := ready.rows (ascii name) visible live
  have executable := classified.mpr ⟨name,m,rfl,entry⟩
  cases v with
  | primitive | symbol => cases executable
  | object i => exact ⟨i,⟨_,.own ready.base prop,read_slot seen⟩,executable,raises entry⟩

end JsProof.Test262.FunctionBuiltinConstruct
