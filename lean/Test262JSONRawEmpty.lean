import Test262JSONRawText
import ObjectTag
import ObjectToPrimitive
import ObjectArrayJoinScan
import ObjectArrayCreate

/-! Closed empty literals use the ordinary string hint. The array's
inherited join visits no elements. An ordinary object's missing tag
selects the ordinary Object tag. No reference to either argument
escapes the failed rawJSON call. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONRaw
open Objects
open GeneratorMeta (V Store ascii)
open Values (Text)

def joinKey : Key := .string (ascii "join")

def emptyHeap : Store :=
  let obj := ({} : Object).put Conversion.toStringKey (.data (.object 2) true false true)
  let arr := ((Reviver.fresh 0).put Conversion.toStringKey (.data (.object 3) true false true)).put
    joinKey (.data (.object 4) true false true)
  ⟨[obj,arr,{},{},{},Reviver.fresh 0,Arrays.build (some 1) 0 []],()⟩

def noGetter : Calls Unit := fun _ _ _ s => (.typeError,s)

def joinOps : ArrayJoin.Ops Unit where
  base := {
    box := fun _ _ => none
    get := fun s i k => Objects.get noGetter s i k (.object i) 4
    has := fun _ _ _ => none
    convert := fun _ _ => none }
  text := fun _ _ => none

def joinEmpty (s : Store) : Option (Outcome Unit V) := do
  let (.normal (.object 4),t) ← Objects.get noGetter s 6 joinKey (.object 6) 4 | none
  let (.normal (.primitive (.number n)),u) ←
    Objects.get noGetter t 6 Assign.lengthKey (.object 6) 4 | none
  guard (decide (n = Values.Number.ofNat 0))
  let (.normal text,v) ← ArrayJoin.scan joinOps ⟨6,0,[44]⟩ u 0 [] 0 | none
  return (.normal (.primitive (.text text)),v)

def tagEmpty (s : Store) : Option (Outcome Unit V) := do
  let (.normal tag,t) ← Objects.get noGetter s 5 Tagging.tagKey (.object 5) 4 | none
  return (.normal (Tagging.render (Tagging.builtin false {}) tag),t)

def emptyOps : Conversion.Operations Unit where
  get s i k := Objects.get noGetter s i k (.object i) 4
  callable _ v := decide (v = .object 2) || decide (v = .object 3)
  call s method receiver args := match method,receiver,args with
    | .object 2,.object 5,[] => tagEmpty s
    | .object 3,.object 6,[] => joinEmpty s
    | _,_,_ => none

def emptyText (array : Bool) : Text := if array then [] else ascii "[object Object]"

theorem empty_array :
    Arrays.literal (some 1) [] = emptyHeap.node 6 ∧
    Get noGetter emptyHeap 6 joinKey (.object 6) 4 (.normal (.object 4),emptyHeap) ∧
    Get noGetter emptyHeap 6 Assign.lengthKey (.object 6) 4
      (.normal (.primitive (.number (Values.Number.ofNat 0))),emptyHeap) ∧
    (∀ ops : ArrayJoin.Ops Unit, ArrayJoin.Visits ops ⟨6,0,[44]⟩ emptyHeap 0 []
      (.normal [],emptyHeap) 0) :=
  ⟨rfl,Objects.get_iff.mpr rfl,Objects.get_iff.mpr rfl,fun _ => .done (by decide)⟩

theorem empty_object :
    Get noGetter emptyHeap 5 Tagging.tagKey (.object 5) 4 (.normal .undef,emptyHeap) ∧
    Tagging.render (Tagging.builtin false {}) .undef = .primitive (.text (emptyText false)) :=
  ⟨Objects.get_iff.mpr rfl,rfl⟩

def FromEmpty (array : Bool) (xs : Text) :=
  Conversion.Ordinary emptyOps emptyHeap (if array then 6 else 5) .string
    (.normal (.primitive (.text xs)),emptyHeap)

theorem empty_text (array : Bool) : FromEmpty array (emptyText array) := by
  cases array <;> exact Conversion.ordinary_iff.mp rfl

end JsProof.Test262.JSONRaw
