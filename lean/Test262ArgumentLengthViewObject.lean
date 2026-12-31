import Test262ArgumentsRules
import ObjectArgumentLaws
import ObjectArrayLocale
import ObjectArrayJoinDispatch
import Test262FunctionProxyMetadata
import Test262NumberText

/-! No formal parameters, hence no mapped indices in either kind of
arguments object. Defining length preserves the remaining descriptors. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentLengthView
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Assign (indexKey lengthKey)
open FunctionDispatch.Effects (PrefixReads Measured Collected provide collected_iff)
open ArgumentScripts (withMethods calleeKey)

def actual (strict : Bool) (xs : List V) : Object :=
  withMethods strict (Arguments.visible 0 xs) 1 2

def changed (strict : Bool) (xs : List V) (n : Nat) :=
  Objects.Properties.install (actual strict xs) lengthKey (Arguments.size n)

def descriptor (n : Nat) : Objects.Properties.Fields := {value := some (num n)}

theorem no_mapping (xs : List V) : ArgumentScripts.aliases 0 [] xs = [] := by
  cases xs <;> rfl

theorem length (strict xs) :
    (actual strict xs).own lengthKey = some (Arguments.size xs.length) := by
  rw [actual,withMethods,Object.own_put_other _ (show lengthKey ≠ .symbol 0 from by decide),
    Object.own_put_other _ (show lengthKey ≠ calleeKey from by decide)]
  exact Arguments.initial_length _ _

theorem defined (strict xs n) :
    Objects.Properties.define (actual strict xs) lengthKey (descriptor n) =
      some (changed strict xs n) := by
  rw [Objects.Properties.define,length]
  rfl

theorem applied (strict xs n) :
    Objects.Properties.Applied (actual strict xs) lengthKey (descriptor n) (changed strict xs n) :=
  Objects.Properties.define_iff.mp (defined strict xs n)

theorem overwritten (strict xs n) :
    (changed strict xs n).own lengthKey = some (Arguments.size n) :=
  Objects.Properties.install_own ..

theorem index (strict xs n k) (small : xs.length ≤ Arrays.maxLength) (valid : k < Arrays.maxLength) :
    (changed strict xs n).own (indexKey k) = (Arguments.atIndex xs k).map Descriptor.fresh := by
  have disjoint : indexKey k ≠ calleeKey := by
    intro eq
    have ok := Arrays.indexKey_parses valid
    rw [eq] at ok
    cases ok
  rw [(applied strict xs n).frame.2.2 _ (Arrays.indexKey_not_length valid),
    actual,withMethods,Object.own_put_other _ (show indexKey k ≠ .symbol 0 from by intro eq; cases eq),
    Object.own_put_other _ disjoint]
  exact Arguments.initial_index _ _ _ small valid

theorem inherited (strict xs n) : (changed strict xs n).prototype = some 0 :=
  (applied strict xs n).frame.1

end JsProof.Test262.ArgumentLengthView
