import Test262StringPatternMethods
import Test262StringPatternBuild

/-! A retained pattern is either an ordinary object with two closed
conversion methods, or a constructed RegExp with a string argument.
Initialize the optional boxed subject after the argument binding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.StringPatternObject
open Objects
open Values (Text)
open StringScripts (World State operations)
open RegExpProtocol (Instance)
open StringPattern (initial)

inductive Argument where
  | ordinary (m : StringPatternMethods.Methods)
  | constructed (s : Text)
  deriving Lean.ToExpr

inductive Stored where
  | ordinary (m : StringPatternMethods.Methods)
  | constructed (r : Instance)

def ctor : List RegExpMatch.Lookup :=
  [⟨RegExpIterator.globalId,PrimitiveHome.key "RegExp",.object StringMatchIterator.ctor⟩,
   ⟨StringMatchIterator.ctor,PrimitiveHome.key "prototype",.object StringFlags.prototype⟩]

def store : Argument → Option (Stored × World)
  | .ordinary m => some (.ordinary m,StringPatternMethods.install m)
  | .constructed s => do
    guard (RegExpMatch.resolve initial ctor)
    let (.normal r,t) ← StringPatternBuild.make operations initial (.primitive (.text s)) | none
    return (.constructed r,t)

inductive Installed : Argument → Stored → World → Prop where
  | ordinary : Installed (.ordinary m) (.ordinary m) (StringPatternMethods.install m)
  | constructed : RegExpMatch.Resolved initial ctor →
      StringPatternBuild.Made operations initial (.primitive (.text s)) (.normal r,t) →
      Installed (.constructed s) (.constructed r) t

theorem installed (ok : store a = some (x,t)) : Installed a x t := by
  cases a with
  | ordinary => cases ok;exact .ordinary
  | constructed =>
    rw [store] at ok
    obtain ⟨_,paths,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨c,u⟩,built,done⟩ := Assign.bind_some_iff.mp rest
    cases c <;> cases done
    exact .constructed (RegExpMatch.resolved (GeneratorMeta.guarded paths))
      (StringPatternBuild.made built)

def receive (s : Text) (h : World) : Bool → Option (Objects.Value × World)
  | false => some (.primitive (.text s),h)
  | true => do
    guard (RegExpMatch.resolve h StringPattern.constructor)
    let (.normal q,u) ← Strings.toText operations h (.primitive (.text s)) | none
    StringScripts.simple (.boxed (.datum (.text q))) u

inductive Received (s : Text) (h : World) : Bool → Objects.Value → World → Prop where
  | literal : Received s h false (.primitive (.text s)) h
  | boxed : RegExpMatch.Resolved h StringPattern.constructor →
      StringPattern.Converted h (.primitive (.text s)) q u →
      StringScripts.simple (.boxed (.datum (.text q))) u = some (v,t) →
      Received s h true v t

theorem received (ok : receive s h box = some (v,t)) : Received s h box v t := by
  cases box with
  | false => cases ok;exact .literal
  | true =>
    rw [receive] at ok
    obtain ⟨_,paths,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨c,u⟩,converted,done⟩ := Assign.bind_some_iff.mp rest
    cases c with
    | normal =>
      exact .boxed (RegExpMatch.resolved (GeneratorMeta.guarded paths))
        (Strings.coerce_iff.mp converted) done
    | _ => cases done

end JsProof.Test262.StringPatternObject
