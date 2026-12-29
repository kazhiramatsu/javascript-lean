import Test262StringPatternLoan
import Test262StringPatternObjectInput

/-! Resolve replace on the String primitive. A pattern variable can
hold a literal or the value of new RegExp with a text argument.
Keep its identity across calls. Resolve @@replace on that identity
only after evaluation of the second argument. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.StringPatternReplace
open Objects
open Values (Text)
open RegExpProtocol (Instance)
open StringScripts (World operations)
open StringPatternBorrow (Frame initial)

inductive Source where
  | literal (p : RegExpSyntax.Literal)
  | constructed (s : Text)
  deriving Lean.ToExpr

def prepare (h : World) : Source → Option (Instance × World)
  | .literal p => some (StringPattern.create p h)
  | .constructed s => do
    guard (RegExpMatch.resolve h StringPatternObject.ctor)
    let (.normal r,t) ← StringPatternBuild.make operations h (.primitive (.text s)) | none
    return (r,t)

inductive Prepared (h : World) : Source → Instance → World → Prop where
  | literal : StringPattern.Created p h r t → Prepared h (.literal p) r t
  | constructed : RegExpMatch.Resolved h StringPatternObject.ctor →
      StringPatternBuild.Made operations h (.primitive (.text s)) (.normal r,t) →
      Prepared h (.constructed s) r t

theorem prepared (ok : prepare h a = some (r,t)) : Prepared h a r t := by
  cases a with
  | literal p =>
    have eq : StringPattern.create p h = (r,t) := Option.some.inj ok
    have yes := StringPattern.created p h
    rw [eq] at yes
    exact .literal yes
  | constructed =>
    rw [prepare] at ok
    obtain ⟨_,paths,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨c,u⟩,built,done⟩ := Assign.bind_some_iff.mp rest
    cases c <;> cases done
    exact .constructed (RegExpMatch.resolved (GeneratorMeta.guarded paths))
      (StringPatternBuild.made built)

def text (s : Text) := Objects.Value.primitive (.text s)
def receiver (s : Text) : Frame := ⟨text s,StringPattern.stringProto,none⟩

def locate (s : Text) := StringPatternBorrow.select (receiver s) .replace

def Located (s : Text) (h t : World) :=
  Get StringScripts.getter h StringPattern.stringProto (PrimitiveHome.key "replace") (text s) 3
    (.normal (.object StringPatternBorrow.replaceId),t)

theorem located (ok : locate s h = some t) : Located s h t :=
  StringPatternBorrow.selected (f := receiver s) (m := .replace) ok

def hook (r : Instance) : RegExpMatch.Lookup :=
  ⟨r.context.id,RegExpProtocol.Kind.replace.key,.object RegExpProtocol.Kind.replace.index⟩

theorem nonnull (s : Text) : Strings.nullish (text s) = false := rfl

end JsProof.Test262.StringPatternReplace
