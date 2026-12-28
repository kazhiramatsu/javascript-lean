import ObjectArrayJoinDispatch
import Test262ComputedDecimalLex
import Test262Computed

/-!
ES2025 §§23.1.3.18 and 23.1.3.36. One newly allocated array contains the assigned string. Its prototype supplies the callable join method. No intrinsic property can be shadowed by the sole index or length.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AccessorCapture
open Values (Text Datum Number)
open Objects
open Classes.DecimalKeys (splitBind)
open Classes.WithComputed (Prim Expression Item Assertion Assignment State)

namespace Single
abbrev Val := Objects.Value
abbrev Store := Heap Unit

def box (s : Text) : Store :=
  let arr : Object := {prototype := some 1}
  let index := arr.put (Assign.indexKey 0) (.fresh (.primitive (.text s)))
  let ready := index.put Assign.lengthKey (.data (.primitive (.number (.ofNat 1))) true false false)
  let proto := ({} : Object).put ArrayJoin.joinKey (.data (.object 2) true false true)
  ⟨[ready,proto,{},{}],()⟩

def base : ArraySearch.Ops Unit where
  box := fun _ _ => none
  get := fun h i k => Objects.get (fun _ _ _ t => (.typeError,t)) h i k (.object i) 2
  has := fun _ _ _ => none
  convert := fun h v => if v = .primitive (.number (.ofNat 1)) then
    some (.normal (.natural 1),h) else none

def ops : ArrayJoin.Ops Unit where
  base := base
  text := fun h v => match v with
    | .primitive (.text s) => some (.normal s,h)
    | _ => none

def dispatch : ArrayJoin.Dispatch Unit where
  base := base
  callable := fun _ f => decide (f = .object 2)
  intrinsic := .object 3
  call := fun h f self args => match f,args with
    | .object 2,[] => (ArrayJoin.invoke ops h self .undef 1).map
        (Objects.Outcome.map fun s => Objects.Value.primitive (.text s))
    | _,_ => none

theorem joined (s : Text) (len : s.length ≤ 9007199254740991) :
    ArrayJoin.invoke ops (box s) (.object 0) .undef 1 = some (.normal s,box s) := by
  let plan : ArrayJoin.Plan := ⟨0,1,[44]⟩
  have adv : ArrayJoin.advance ops plan (box s) 0 [] = some (.normal s,box s) := by
    change (do
      let bytes ← ArrayJoin.append [] s
      pure (Objects.Completion.normal bytes,box s)) = _
    rw [ArrayJoin.append, List.length_nil,Nat.zero_add,ite_eq_left len]
    rfl
  change ArrayJoin.scan ops plan (box s) 0 [] 1 = _
  rw [ArrayJoin.scan,adv]
  rfl

theorem dispatches (s : Text) (len : s.length ≤ 9007199254740991) :
    ArrayJoin.stringify dispatch (box s) (.object 0) =
      some (.normal (.primitive (.text s)),box s) := by
  change (ArrayJoin.invoke ops (box s) (.object 0) .undef 1).map
    (Objects.Outcome.map fun bytes => Objects.Value.primitive (.text bytes)) = _
  rw [joined s len]
  rfl

theorem conversion (s : Text) (len : s.length ≤ 9007199254740991) :
    ArrayJoin.Stringifies dispatch (box s) (.object 0)
      (.normal (.primitive (.text s)),box s) ∧
    ∃ n, ArrayJoin.Executes ops (box s) (.object 0) .undef (.normal s,box s) n ∧ n ≤ 1 :=
  ⟨ArrayJoin.stringify_iff.mp (dispatches s len),ArrayJoin.invoke_iff.mp (joined s len)⟩

end Single

end JsProof.Test262.AccessorCapture
