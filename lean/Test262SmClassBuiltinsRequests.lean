import Test262SmClassBuiltinsArguments
import ObjectDynamicFunction

/-!
Each closed supported constructor family admits a request with the selected prototype and the exact source argument list. The retained public heap is projected to the properties queried by the script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassBuiltins
open Objects
open GeneratorMeta (ascii V key flag num str)
open TypedArrays (Element)

inductive Layout where
  | ordinary
  | object
  | function
  | family
  deriving DecidableEq

def Job.shape : Job → Layout
  | .object => .object
  | .function => .function
  | .native _ | .typed .. => .family
  | _ => .ordinary

-- Construction rules retain branch-sensitive inputs and the results
-- relevant to the source. No calendar calculation, match operation,
-- collection insertion or pending reaction is observed.
inductive Initiated (i proto : Nat) : Job → List V → Prop
  | function : DynamicFunction.separate [] = ⟨[],[]⟩ → Initiated i proto .function []
  | object : Initiated i proto .object []
  | boolean : Initiated i proto .boolean []
  | error : Initiated i proto .error []
  | native : Initiated i proto (.native e) []
  | number : Initiated i proto .number []
  | string : Initiated i proto .string []
  | now : Initiated i proto (.date .current) []
  | instant : Initiated i proto (.date .instant) [num 5]
  | components : Initiated i proto (.date .components) [num 5,num 10]
  | regexp : Initiated i proto (.regexp .empty) []
  | literal : Initiated i proto (.regexp .literal) [.object 8]
  | pattern : Initiated i proto (.regexp .string) [str "String Argument"]
  | collection : Initiated i proto (.collection c) []
  | buffer : Initiated i proto .buffer []
  | shared : Initiated i proto .shared []
  | data : DataSlot outside i proto → Initiated i proto (.data outside) [.object 8]
  | array {a : Items} : Arrays.Constructs (some proto) a.values (some (a.object proto)) →
    Arrays.lengthOf (a.object proto) = some (a.length,true) →
    (a.object proto).prototype = some proto → Initiated i proto (.array a) a.values
  | typed : Backed e mode i → Initiated i proto (.typed e mode) mode.values
  | promise : NoopExecutor → Initiated i proto .promise [.object 8]

theorem initiates (j : Job) (i proto : Nat) : Initiated i proto j j.values := by
  cases j with
  | function => exact .function DynamicFunction.zero_arguments
  | object => exact .object
  | boolean => exact .boolean
  | error => exact .error
  | native => exact .native
  | number => exact .number
  | string => exact .string
  | date d => cases d with
    | current => exact .now
    | instant => exact .instant
    | components => exact .components
  | regexp v => cases v with
    | empty => exact .regexp
    | literal => exact .literal
    | string => exact .pattern
  | collection => exact .collection
  | buffer => exact .buffer
  | shared => exact .shared
  | data => exact .data (accepts_foreign _ _ _)
  | array a =>
    obtain ⟨built,size,link⟩ := array_items a proto
    exact .array built size link
  | typed => exact .typed (backed _ _ _)
  | promise => exact .promise (fun s => ⟨s.allocated,rfl,rfl⟩)

theorem Initiated.arguments {j i p xs} (ok : Initiated i p j xs) : xs = j.values := by
  cases ok <;> rfl

end JsProof.Test262.SmClassBuiltins
