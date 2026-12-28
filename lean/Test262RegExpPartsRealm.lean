import Test262RegExpPartsLiteral

/-! The default literal species has its original [[OriginalSource]]
and [[OriginalFlags]] identified with the same literal. Sticky execution
of a successful clone uses the existing matcher and capture allocation,
including fresh lastIndex writes on the splitter only. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpParts
open Objects
open RegExpMatchAll (Matcher)
open RegExpProtocol (Instance)
open StringScripts (State World)
open Values (Text)
open StringCast (Registry)
open StringMatchIterator (ctor builtinExec)

def intrinsic (scope : StringFlags.Scope) (i : ObjectId) (p : Literal) :
    RegExpConstructor.Ops State :=
  {RegExpMatch.nativeOps scope i none with
    original := fun x => if i = x then some p.pattern else none
    accepts := p.accepts}

def build (scope : StringFlags.Scope) (source : Option Literal) :
    RegExpMatch.Construct := fun h c i f => do
  let p ← source
  if c = ctor then RegExpConstructor.run (intrinsic scope i p) h i f else none

theorem build_iff :
    build scope (some p) h c i f = some out ↔
      c = ctor ∧ RegExpConstructor.Built (intrinsic scope i p) h i f out := by
  rw [build]
  dsimp only [Bind.bind,Option.bind]
  split
  next hit => rw [and_iff_right hit,RegExpConstructor.run_iff]
  next ne =>
    constructor
    · intro eq;cases eq
    · intro bad;exact False.elim (ne bad.1)

theorem internal (scope : StringFlags.Scope) (p : Literal) (i : ObjectId) (v : Bool) (h : World) :
    RegExpConstructor.Selected (intrinsic scope i p) i v h
      (.normal (.primitive (.text p.pattern)),h) := by
  apply RegExpConstructor.branded _ v h
  simp only [intrinsic,ite_true]

def standard (src : Option Instance) (p : Option Literal) (ms : Registry) :=
  let scope := RegExpMatches.scope src
  let base := RegExpMatch.operations scope none (build scope p)
  {base with strings := {(StringCast.ops ms).strings with isRegExp := base.strings.isRegExp}}

def execute (ms : Registry) (p : Option Literal) (m : Matcher) :=
  RegExpCore.dispatch (RegExpThrow.ops ms) (fun i => p.bind fun x => x.code m i) builtinExec

def budget (s : Text) := 2*s.length + 2

def ops (src : Option Instance) (p : Option Literal) (ms : Registry) :
    RegExpSplit.Ops State :=
  ⟨standard src p ms,execute ms p,RegExpSteps.ops.arrayPrototype,budget,512⟩

theorem sticky_execution (ms : Registry) (p : Literal) (i : ObjectId) (h : World) (s : Text) :
    let m := RegExpConstructor.ready i p.pattern p.flags
    let slots : RegExpCore.Slots := p.code m
    slots i = some p.clone ∧
      (execute ms (some p) m).builtin h i s =
        RegExpCore.builtin (RegExpThrow.ops ms) slots h i s := by
  exact ⟨recognized p i,rfl⟩

end JsProof.Test262.RegExpParts
