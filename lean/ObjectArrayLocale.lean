import ObjectTypedLocaleParts

/-!
ECMA-262 (2025) §23.1.3.32 and ECMA-402 (2025) §20.5.1.
LengthOfArrayLike occurs once before any element is read. The caller
supplies the host separator and the argument list for Invoke. An Intl
implementation passes both optional arguments, including undefined.
A missing property and a null value contribute an empty part without a call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.ArrayLocale
open Values
open TypedArrays.Locale (Ops formed)
open ArrayJoin (Plan Visits Picks scan render)
variable {S : Type}

def prepare (ops : Ops S) (h : Heap S) (receiver : Value)
    (sep : Text) (args : List Value) : Option (Outcome S Plan) :=
  Outcome.after (ArraySearch.toObject ops.base h receiver) fun i t =>
    (ArrayJoin.measure (ops.adapt args) t i).map
      (Outcome.map fun n => ⟨i,n,sep⟩)

def run (ops : Ops S) (h : Heap S) (receiver : Value) (sep : Text)
    (args : List Value) (fuel : Nat) : Option (Outcome S Text) :=
  Outcome.after (prepare ops h receiver sep args) fun p t =>
    scan (ops.adapt args) p t 0 [] fuel

inductive Ran (ops : Ops S) (h : Heap S) (receiver : Value)
    (sep : Text) (args : List Value) : Outcome S Text → Nat → Prop where
  | typeError : prepare ops h receiver sep args = some (.typeError,t) →
      Ran ops h receiver sep args (.typeError,t) 0
  | thrown : prepare ops h receiver sep args = some (.throwValue e,t) →
      Ran ops h receiver sep args (.throwValue e,t) 0
  | ready : prepare ops h receiver sep args = some (.normal p,t) →
      Visits (ops.adapt args) p t 0 [] out n → Ran ops h receiver sep args out n

variable {ops : Ops S} {h t u : Heap S} {receiver : Value} {sep : Text}
  {args : List Value} {out result : Outcome S Text} {cost fuel other id : Nat}

theorem run_iff : run ops h receiver sep args fuel = some out ↔
    ∃ work, Ran ops h receiver sep args out work ∧ work ≤ fuel := by
  constructor
  · intro ok
    obtain ⟨⟨setup,current⟩,start,rest⟩ := Assign.bind_some_iff.mp ok
    cases setup with
    | typeError => cases rest;exact ⟨_,.typeError start,Nat.zero_le _⟩
    | throwValue => cases rest;exact ⟨_,.thrown start,Nat.zero_le _⟩
    | normal p =>
      obtain ⟨n,steps,room⟩ := ArrayJoin.scan_iff.mp rest
      exact ⟨n,.ready start steps,room⟩
  · rintro ⟨n,ran,room⟩
    cases ran with
    | typeError start | thrown start => rw [run,Outcome.after,start];rfl
    | ready start steps => rw [run,Outcome.after,start];exact steps.run room

theorem Ran.unique (a : Ran ops h receiver sep args out cost)
    (b : Ran ops h receiver sep args result other) : out = result :=
  Option.some.inj ((run_iff.mpr ⟨_,a,Nat.le_add_right _ other⟩).symm.trans
    (run_iff.mpr ⟨_,b,Nat.le_add_left _ cost⟩))

theorem from_pieces {parts : List Text}
    (measured : ArrayJoin.measure (ops.adapt args) h id = some (.normal parts.length,t))
    (picks : Picks (ops.adapt args) id t 0 parts u)
    (room : (render sep 0 [] parts).length ≤ 9007199254740991) :
    Ran ops h (.object id) sep args (.normal (render sep 0 [] parts),u) parts.length := by
  refine .ready (p:=⟨id,parts.length,sep⟩) ?_ (formed picks (Nat.zero_add _).symm room)
  change (ArrayJoin.measure (ops.adapt args) h id).map (Outcome.map _) = _
  rw [measured]
  rfl
end JsProof.Objects.ArrayLocale
