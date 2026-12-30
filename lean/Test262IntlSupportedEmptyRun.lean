import Test262IntlSupportedEmptyReceiver
import Test262IntlSupportedEmptyCount
import Test262IntlSupportedEmptyCall

/-!
The preparation of the getter descriptor is common to both
Object.prototype tests. The ordinary empty literals compared by
compareArray need only their length and the lack of indexed items.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSupportedEmpty
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Intl.Filter
open Intl (Service)

structure Installed : Prop where
  define : Properties.DefinesMany hooks before 3 0 8 (.normal (.object 0),after)
  descriptor : (after.node 0).bind (fun o => o.own matcher) = some installed

structure Throwing : Prop where
  setUp : Installed
  poison : ∀ h receiver, calls .poisoned fn receiver [] h =
    (.throwValue (.object (log h receiver).nodes.length),((log h receiver).allocate {}).2)
  /-- Covers no arguments, [], and [], undefined. -/
  safe : ∀ request, Defaulted .poisoned request

structure Compared : Prop where
  reference : Arrays.literal (some 5) [] = some array
  expected : Get (calls .plain) (start .plain) 9 Assign.lengthKey (.object 9) 1
    (.normal (ArrayCallback.indexValue 0),start .plain)
  actual : ∀ request, Defaulted .plain request

def Observed (s : Service) : Test → Prop
  | .omitted => Compared
  | .poison => Throwing
  | .counted => Installed ∧ CheckedLoop
  | .receivers => Extracted s

theorem observed (s : Service) (test : Test) : Observed s test := by
  have install : Installed := ⟨defined,attributes⟩
  cases test with
  | omitted => exact (⟨rfl,emptyLength .plain,defaulted .plain⟩ : Compared)
  | poison => exact (⟨install,harmful,defaulted .poisoned⟩ : Throwing)
  | counted => exact And.intro install checked
  | receivers => exact extracted s

def admissible : Service → Bool
  | .duration | .relative | .list | .segmenter => true
  | _ => false

def helpersFor : Test → Bool
  | .omitted => true
  | _ => false

def verify (helpers : Bool) (p : Program) :=
  decide (helpersFor p.test = helpers) && admissible p.owner && IntlReject.available ⟨p.owner,true⟩

structure Passed (helpers : Bool) (p : Program) : Prop where
  includes : helpersFor p.test = helpers
  owner : admissible p.owner = true
  selected : IntlReject.Available ⟨p.owner,true⟩
  method : IntlReject.Exposed p.owner
  observations : Observed p.owner p.test

theorem verified {helpers p} (ok : verify helpers p = true) : Passed helpers p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true] at ok
  have selected := IntlReject.present ok.2
  exact ⟨of_decide_eq_true ok.1.1,ok.1.2,selected,selected.method rfl,observed ..⟩

end JsProof.Test262.IntlSupportedEmpty
