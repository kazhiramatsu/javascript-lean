import ObjectIntlCanonicalEffect

/-!
Conversion of the first element writes the second element. The
original captured length is two. A read-only snapshot of the starting
object would miss the successful second HasProperty and indexed Get.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Canonical.Change
open Values (Text)
open Effect (Log Memory ordinary log pair)
open Locales (text)
open Assign (indexKey lengthKey)
open Conversion (toStringKey)

def actor := ordinary.put toStringKey (.fresh (.object 6))
def initial := Effect.start actor (.object 4)
def first := log initial .length
def before := log (log first (.has 0)) (.read 0)
def primitive := log before (.convert (.symbol 11))
def lookup := log primitive (.convert toStringKey)
def called := log lookup (.call 6 (.object 4) [])
def saved (b : Text) :=
  called.setNode 3 ((pair (.object 4)).put (indexKey 1) (.fresh (text b)))
def next (b : Text) := log (saved b) (.write 1 (text b))
def found (b : Text) := log (next b) (.has 1)
def final (b : Text) := log (found b) (.read 1)

def write (h : Memory) (b : Text) :=
  set Effect.reject h 3 (indexKey 1) (text b) (.object 3) 2

def conversion (a b : Text) : Conversion.Operations Log where
  get h i k := get Effect.reject (log h (.convert k)) i k (.object i) 2
  callable _ m := decide (m = .object 6)
  call h fn self args := do
    guard (fn = .object 6 ∧ self = .object 4 ∧ args = [])
    let changed ← write (log h (.call 6 self args)) b
    changed.bind fun accepted post => do
      guard accepted
      return (.normal (text a),log post (.write 1 (text b)))

def options (a b : Text) := Effect.ops Effect.reject (conversion a b)

structure Mutation (a b : Text) : Prop where
  absent : (Effect.indexed Effect.reject).has initial 3 (indexKey 1) =
    some (.normal false,log initial (.has 1))
  noHook : Get Effect.reject primitive 4 (.symbol 11) (.object 4) 2 (.normal .undef,primitive)
  method : Get Effect.reject lookup 4 toStringKey (.object 4) 2 (.normal (.object 6),lookup)
  updated : Set Effect.reject called 3 (indexKey 1) (text b) (.object 3) 2 (.normal true,saved b)
  converted : Conversion.Exotic.Converts (conversion a b) 11 before (some .string) (.object 4)
    (.normal (text a),next b)
  present : (options a b).indexed.has (next b) 3 (indexKey 1) = some (.normal true,found b)
  second : (options a b).indexed.get (found b) 3 (indexKey 1) = some (.normal (text b),final b)
  order : (final b).extra = [.length,.has 0,.read 0,.convert (.symbol 11),.convert toStringKey,
    .call 6 (.object 4) [],.write 1 (text b),.has 1,.read 1]

theorem mutation (a b : Text) : Mutation a b :=
  ⟨rfl,get_iff.mpr rfl,get_iff.mpr rfl,set_iff.mpr rfl,
    Conversion.Exotic.run_iff.mp rfl,rfl,rfl,rfl⟩

theorem converts {a b aa} (ok : canonical a = some aa) :
    render (options a b) before (.object 4) = some (.normal a,next b) := by
  have value : (options a b).strings.codec.asText (text a) = some (.normal a) := by
    change (if Strings.allowed a then some (Completion.normal a) else none) = _
    rw [(accepted ok).input]; rfl
  exact Strings.coerce_iff.mpr (.value (mutation a b).converted value)

end JsProof.Objects.Intl.Canonical.Change
