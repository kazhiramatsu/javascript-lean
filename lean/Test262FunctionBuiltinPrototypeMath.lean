import Test262FunctionBuiltinPrototypeMember
import Test262MethodExtensions
import Test262ConstantNumbers

/-! Math names can be returned in any implementation order. Newer
standard methods are admitted separately. Symbol keys are excluded
by the actual GetOwnPropertyNames filter before the visits. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBuiltinPrototype
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Properties (Method Table intrinsicArity standard)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open Values (Number)

inductive Field where
  | method (m : Method)
  | number (name : String) (n : Constants.Positive)

def Field.origin : Field → Prop
  | .method m => m.owner = ["Math"] ∧
      (m ∈ standard "Math" ∨ m ∈ MethodExtensions.edition26)
  | .number name n => Constants.math name = some n

def Field.label : Field → String
  | .method m => m.key
  | .number name _ => name

def Field.desc : Field → Descriptor
  | .method _ => .data (.object 4) true false true
  | .number _ n => .data (.primitive (.number n.value)) false false false

def Field.value : Field → V
  | .method _ => .object 4
  | .number _ n => .primitive (.number n.value)

def Field.member : Field → Object
  | .method m => ordinary m
  | .number .. => {}

def Field.heap (f : Field) : Store :=
  let obj := ({ prototype := some 0 } : Object).put (key f.label) f.desc
  ⟨[protoNode 2 none,protoNode 3,classNode 0,classNode 1,f.member,obj],()⟩

def Field.Seen (f : Field) :=
  Get FunctionSurface.call f.heap 5 (key f.label) (.object 5) 1 (.normal f.value,f.heap) ∧
    match f with
    | .number _ n => f.value = .primitive (.number n.value)
    | .method _ => f.value = .object 4 ∧ Absent f.heap 4

theorem read_entry (f : Field) : f.Seen := by
  cases f with
  | method m =>
    exact ⟨⟨_,.own rfl (Object.own_put _ _ (Field.desc (.method m))),.data⟩,
      rfl,_,rfl,rfl,get_iff.mpr rfl⟩
  | number s v =>
    exact ⟨⟨_,.own rfl (Object.own_put _ _ (Field.desc (.number s v))),.data⟩,rfl⟩

def strings (fs : List Field) :=
  fs.map fun f => Enumerate.nameValue (key f.label)

structure Inventory (keys : List Key) (fs : List Field) : Prop where
  known : ∀ f ∈ fs, f.origin
  names : keys.filterMap Enumerate.onlyNames = strings fs
  size : fs.length ≤ 2^53

def Group (keys : List Key) (fs : List Field) :=
  Enumerate.fromKeys .names 5 keys = .finish (strings fs) ∧
  Visits fs (fun f => f.origin ∧ f.Seen)

theorem surveyed (source : Inventory ks xs) : Group ks xs := by
  refine ⟨?_,visits source.size (fun f hit => ⟨source.known f hit,read_entry f⟩)⟩
  rw [Enumerate.fromKeys,source.names]

theorem math_size : (standard "Math").length = 36 := rfl

end JsProof.Test262.FunctionBuiltinPrototype
