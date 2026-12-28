import Test262RegExpFlagRowsAllocation

/-! Syntax errors retain the uninitialized RegExp and allocate a
distinct error object. The wrapper checks its constructor before it
continues to the next expression in the same Script. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpFlagRows
open Objects
open Values (Text)
open RegExpSpelling (invalid legal)
open RegExpInvalid (regexpName syntaxName syntaxPrototype)
open RegExpUnicodeError (Extends names proto next readBack thrown_name)
open StringFlags (Realm create)
open StringScripts (State World)

structure Failure (r : Realm) (f : Text) : Prop where
  expected : syntaxName.Read r.heap
  named : regexpName.Read r.heap
  primitive : ops.strings.isRegExp r.heap (request f).value = some (.normal false,r.heap)
  prototype : Get ops.getter r.heap ops.ctor RegExpConstructor.protoKey (.object ops.ctor) ops.fuel
    (.normal (.object ops.proto),r.heap)
  reason : RegExpFault.Rejects [] f
  thrown : RegExpSyntaxError.Raised ops invalid syntaxPrototype (request f)
    r.heap (next r.heap).1 (next r.heap).2
  observed : (readBack (next r.heap).1).Read (next r.heap).2

theorem failed {r : Realm} (known : Extends r.heap)
    (size : Strings.allowed f = true) (bad : invalid [] f = true) : Failure r f :=
  ⟨(names known).1,(names known).2,rfl,proto known,RegExpSpelling.rejected bad,
    RegExpSyntaxError.raised (ops := ops) (test := invalid) (x := request f)
      rfl (proto known) size bad syntaxPrototype,thrown_name known⟩

theorem Failure.stops {r : Realm} (no : Failure r f)
    (k : Objects.Value → World → Option (Outcome State A)) :
    Outcome.after (RegExpSyntaxError.run ops invalid syntaxPrototype (request f) r.heap) k =
      some (.throwValue (.object (next r.heap).1),(next r.heap).2) :=
  RegExpSyntaxError.interrupted no.thrown k

inductive Row where
  | create (flags : Text)
  | raises (flags : Text)
  deriving Repr, Lean.ToExpr

def verify : Row → Bool
  | .create f => Strings.allowed f && legal f
  | .raises f => Strings.allowed f && invalid [] f

def advance (r : Realm) : Row → Realm
  | .create f => (create r f).2
  | .raises _ => {r with heap := (next r.heap).2}

inductive Step (r : Realm) : Row → Prop where
  | success : Success r f → Step r (.create f)
  | failure : Failure r f → Step r (.raises f)

theorem step {r : Realm} (known : Extends r.heap) (ok : verify x = true) : Step r x := by
  cases x with
  | create f =>
    obtain ⟨size,yes⟩ := Bool.and_eq_true_iff.mp ok
    exact .success (initialized known size yes)
  | raises f =>
    obtain ⟨size,no⟩ := Bool.and_eq_true_iff.mp ok
    exact .failure (failed known size no)

theorem frame {r : Realm} (x : Row) (old : r.heap.node i = some o) :
    (advance r x).heap.node i = some o := by
  cases x with
  | create => exact Heap.allocate_preserves old _
  | raises => exact Heap.allocate_preserves (Heap.allocate_preserves old _) _

theorem preserved {r : Realm} (known : Extends r.heap) (x : Row) :
    Extends (advance r x).heap :=
  fun i o old => frame x (known i o old)

end JsProof.Test262.RegExpFlagRows
