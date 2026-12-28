import Test262WithTypedDelegate
import ObjectDefineOwn

/-!
The ordinary object is fresh. Its direct prototype is the Int32Array, with the private buffer at slot 3. Only NaN, env and @@unscopables are consulted through the chain. Unused inherited properties are omitted. The callback throws the distinguished ReferenceError tag 14. Both paths preserve every byte of every buffer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WithTyped
open Objects
open Objects.TypedArrays (Fixed)
open Objects.DataViews (Bytes)
open GeneratorMeta (ascii key num)
open WithEval (environment globalScope)

def array (count : Nat) : Fixed := ⟨2,3,.int32,count⟩

def global : Object :=
  { properties := [
    (key "typedArray",.data (.object 2) true true false),
    (key "env",.data (.object 1) true true false),
    (key "NaN",.data (.primitive (.number .nan)) false false false)] }

def object : Object := { prototype := some 2 }

def fields (v : Objects.Value) : Objects.Properties.Fields :=
  { configurable := some true,value := some v }

def configured (v : Objects.Value) : Object :=
  { object with properties := [(key "NaN",.data v false false true)] }

theorem configured_own (v) : Objects.Properties.Applied object (key "NaN")
    (fields v) (configured v) := Objects.Properties.define_iff.mp rfl

abbrev Storage := Heap Bytes

def realm (o : Object) (mem : Bytes) : Storage := ⟨[global,o,{},{}],mem⟩

def start (v : Objects.Value) (mem : Bytes) : Option Storage := do
  let o ← Objects.Properties.define object (key "NaN") (fields v)
  pure (realm o mem)

theorem started (v mem) : start v mem = some (realm (configured v) mem) := rfl

def chain := [environment,globalScope]

def context (strict : Bool) := WithEval.context Bytes "NaN" strict

theorem retained (strict v mem) :
    Compound.Env.Resolves (context strict) (realm (configured v) mem) chain
      (.normal (some environment),realm (configured v) mem) :=
  Compound.Env.resolve_iff.mp rfl

def erase (strict : Bool) (h : Storage) : Option Storage := do
  let (.object id,t) ← WithEval.fetch (WithEval.context Bytes "env" strict)
    chain globalScope h | none
  let (.normal true,u) ← Test262.Properties.delete t id (key "NaN") | none
  pure u

theorem deleted (strict v mem) : erase strict (realm (configured v) mem) =
    some (realm object mem) := rfl

theorem removed (strict count mem) :
    Absent (array count).record (context strict).name 1 (realm object mem) :=
  ⟨object,.nan,rfl,rfl,rfl,nan_key,fun ok =>
    Bool.false_ne_true ((nan_invalid _).symm.trans (valid_iff.mpr ok))⟩

def referenceError : Objects.Value := .object 14

def assign (strict : Bool) (count : Nat) (rhs : Objects.Value) (h : Storage) :
    Option (Outcome Bytes Objects.Value) := do
  let t ← WithEval.claim (context strict) chain environment h
  let u ← erase strict t
  let out ← write (context strict) (array count).record 1 rhs u
  pure (out.map (fun _ => rhs))

theorem interrupted (count v rhs mem) :
    assign true count rhs (realm (configured v) mem) =
      some (.throwValue referenceError,realm object mem) := by
  exact GeneratorMeta.repack (WithEval.claim_iff.mpr (retained ..))
    (GeneratorMeta.repack (deleted ..)
      (GeneratorMeta.repack (x := (.throwValue referenceError,realm object mem))
        (strict_gone rfl (removed true count mem) rhs) rfl))

theorem delegated (count v rhs mem) :
    assign false count rhs (realm (configured v) mem) =
      some (.normal rhs,realm object mem) := by
  exact GeneratorMeta.repack (WithEval.claim_iff.mpr (retained ..))
    (GeneratorMeta.repack (deleted ..)
      (GeneratorMeta.repack
        (sloppy_gone rfl (show (1 : Nat) ≠ 2 by decide) (removed false count mem) rhs) rfl))

end JsProof.Test262.WithTyped
