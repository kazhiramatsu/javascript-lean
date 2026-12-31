import Test262FunctionHeritageRead

/-! Project a fresh realm's relevant data slots. Use constructor 9 for a closed local function in each independent section. It inherits both Function.prototype's immutable symbol method and its ordinary call and bind methods. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionMembership
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight truth tag Picked ordinary hooks readAt)

abbrev method : Nat := 2
abbrev fnCtor : Nat := 3
abbrev objCtor : Nat := 4
abbrev arrayCtor : Nat := 5
abbrev arrow : Nat := 7
abbrev empty : Nat := 8
abbrev localFn : Nat := 9
abbrev holder : Nat := 11
abbrev overrideFn : Nat := 12

def builtin (p : ObjectId) : Object :=
  {prototype := some 1,properties := [(key "prototype",.data (.object p) false false false)]}

def signature (k : String) (id : ObjectId) := (key k,FunctionSurface.intrinsic id)

def own (s : String) (v : V) := (key s,Descriptor.fresh v)
def plainObj (fields : List (Key × Descriptor)) : Object :=
  {prototype := some 0,properties := fields}

def fn : Object := {prototype := some 1}

def fp : Object := plainObj [
  (tag,.data (.object method) false false false),signature "call" 13,signature "bind" 14]

def initial : Store :=
  ⟨[{},fp,fn,builtin 1,builtin 0,builtin 6,plainObj [],fn,plainObj [],
    FunctionHeritage.constructorObject 10,FunctionHeritage.instanceProto localFn,
    plainObj [own "x" (.object localFn)],fn,fn,fn],()⟩

def callable : Nat → Bool
  | 1 | 2 | 3 | 4 | 5 | 7 | 9 | 12 | 13 | 14 => true
  | _ => false

abbrev base := ordinary callable
abbrev instanceOps := hooks method base

theorem methods :
    Picked initial fnCtor (key "prototype") 1 ∧ Picked initial 1 tag method ∧
    Picked initial method (key "call") 13 ∧
    fp.own tag = some (.data (.object method) false false false) :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,rfl⟩

end JsProof.Test262.FunctionMembership
